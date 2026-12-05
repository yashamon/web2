/- SgoFrozen.lean — a frozen zone of checkmate's count stays as it is.

   Rule 6.4 of the app, the count sharpened (the engine's flag FROZEN). White is the attacker, A an
   alive set of his, S its white stones (`Sw A D`). S cuts the rest of the board into zones (SgoMateZ).
   A zone Z is frozen on D (`Frozen`) when
     - it holds no empty point,
     - no chain of it is captured on D at any reading of the turn (the turn it is trapped on, read by
       Conditions 3 and 5, or any other, read by Condition 4), and
     - no q-group of it decoheres (rule 5.5).
   `frozen_run`: whatever Black plays alone (the app's turns), every point of Z and every point next to
   Z keeps its cell, kind and stamp.

   The proof. No empty point lies in Z or next to it (the points next to Z are white stones of A).
   So Black never plays there. The rules read a chain of Z through Z, the points next to Z, and whether
   the chains of those points have a liberty: the chains of A always have one (the life theorem,
   `wall_libs`). So a chain of Z is captured on a display of the run exactly when it is captured on D
   (`isCaptured_agree`), and that never happens. q-stones of Z change only next to a captured chain, or
   by the decoherence, which reads the same things.

   `score_frz` then sharpens SgoScore.score_app: a frozen zone counts as it stands, Black's stones for
   Black, White's for White, q-stones for neither.
-/
import SgoScore

open SgoGo SgoDisplay SgoInv SgoSwap SgoLife SgoZone SgoZoneRun SgoSolo SgoSoloZ SgoSafeZ SgoMate
  SgoMateZ SgoDeco SgoScore

namespace SgoFrozen

variable {n : Nat}

/-! ### Lists -/

theorem all_pw {l : List Nat} {p q : Nat → Bool} (h : ∀ x, x ∈ l → p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a (List.mem_cons_self a t), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem any_pw {l : List Nat} {p q : Nat → Bool} (h : ∀ x, x ∈ l → p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self a t), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-! ### The setting: a zone, the points next to it, the wall -/

/-- A point of the board next to Z, outside it. -/
def Bd (n : Nat) (Z : Nat → Prop) (v : Nat) : Prop :=
  ¬ Z v ∧ v ∈ allIdx n ∧ ∃ u, Z u ∧ adjI n v u = true

/-- X and Y have the same cells on Z and next to it. -/
def GetAgree (X Y : Display n) (Z : Nat → Prop) : Prop :=
  ∀ q, Z q ∨ Bd n Z q → X.get q = Y.get q

/-- The wall: each neighbor of Z outside it is white, and its chain has a liberty. -/
def WallL (X : Display n) (Z : Nat → Prop) : Prop :=
  ∀ u v, Z u → v ∈ allIdx n → adjI n v u = true → ¬ Z v →
    kindAt X v = some .w ∧ noLibD X (componentD X v) = false

section
variable {X Y E : Display n} {Z : Nat → Prop}

theorem GetAgree.symm (h : GetAgree X Y Z) : GetAgree Y X Z := fun q hq => (h q hq).symm

theorem GetAgree.trans (h1 : GetAgree X Y Z) (h2 : GetAgree Y E Z) : GetAgree X E Z :=
  fun q hq => (h1 q hq).trans (h2 q hq)

theorem GetAgree.kind (h : GetAgree X Y Z) {q : Nat} (hq : Z q ∨ Bd n Z q) :
    kindAt X q = kindAt Y q := kind_of_get (h q hq)

theorem GetAgree.occ (h : GetAgree X Y Z) {q : Nat} (hq : Z q ∨ Bd n Z q) :
    occD X q = occD Y q := occ_eq_of_kind (h.kind hq)

theorem GetAgree.stamp (h : GetAgree X Y Z) {q : Nat} (hq : Z q ∨ Bd n Z q) :
    stampAt X q = stampAt Y q := by
  unfold stampAt
  rw [h q hq]

theorem GetAgree.agreeZ (h : GetAgree X Y Z) : AgreeZ X Y Z := fun _ hx => h.kind (Or.inl hx)

theorem WallL.seal (h : WallL X Z) : Seal X Z := fun u v hu hvb hadj hv =>
  (h u v hu hvb hadj hv).1

/-- A point of the board next to a list of points of Z lies in Z or next to it. -/
theorem near {l : List Nat} (hl : ∀ r, r ∈ l → Z r) {z : Nat} (hzb : z ∈ allIdx n)
    (h : l.any (fun q => adjI n z q) = true) : Z z ∨ Bd n Z z := by
  rcases List.any_eq_true.mp h with ⟨r, hr, hadj⟩
  by_cases hz : Z z
  · exact Or.inl hz
  · exact Or.inr ⟨hz, hzb, r, hl r hr, hadj⟩

/-- A point next to Z, outside it, is a wall stone. -/
theorem bd_wall (hw : WallL X Z) {v : Nat} (hv : Bd n Z v) :
    kindAt X v = some .w ∧ noLibD X (componentD X v) = false := by
  rcases hv with ⟨hvZ, hvb, u, hu, hadj⟩
  exact hw u v hu hvb hadj hvZ

/-- **The chains seen from Z.** The chain of a stone of Z, or next to Z, is the same chain on X and
    on Y and lies in Z; or it has a liberty on both. -/
theorem chain_dich (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : Z z ∨ Bd n Z z) {k : DKind} (hk : kindAt X z = some k) :
    (Z z ∧ ¬ Exits X Z z ∧ ∀ q, q ∈ componentD X z ↔ q ∈ componentD Y z) ∨
    (noLibD X (componentD X z) = false ∧ noLibD Y (componentD Y z) = false) := by
  rcases hz with hz | hb
  · have hkY : kindAt Y z = some k := by rw [← hag.kind (Or.inl hz)]; exact hk
    by_cases hex : Exits X Z z
    · right
      have hexY : Exits Y Z z := (exits_iff hag.agreeZ hwX.seal hwY.seal hz hk).mp hex
      have one : ∀ {W : Display n}, WallL W Z → kindAt W z = some k → Exits W Z z →
          noLibD W (componentD W z) = false := by
        intro W hw hkW hexW
        rcases first_exit hw.seal hz hkW hexW with ⟨u, v, hu, hv, hvb, hadj, _, hvc⟩
        have h1 := (hw u v hu hvb hadj hv).2
        rw [noLibD_congr W _ _ (componentD_eq_mem W z v k hzb hkW hvc)] at h1
        exact h1
      exact ⟨one hwX hk hex, one hwY hkY hexY⟩
    · exact Or.inl ⟨hz, hex, comp_iff hag.agreeZ hwX.seal hwY.seal hz hk hex⟩
  · right
    have hbY : Bd n Z z := hb
    exact ⟨(bd_wall hwX hb).2, (bd_wall hwY hbY).2⟩

/-- On a list of points of Z, X and Y agree on liberties. -/
theorem noLib_l (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {l : List Nat}
    (hl : ∀ r, r ∈ l → Z r) : noLibD X l = noLibD Y l :=
  noLib_agree hag.agreeZ hwX.seal hwY.seal hl

/-- The stones next to a list of points of Z, read on X and on Y: the same list. -/
theorem adj_filter (hag : GetAgree X Y Z) {l : List Nat} (hl : ∀ r, r ∈ l → Z r) :
    ((allIdx n).filter fun z => occD X z && !l.contains z && l.any fun q => adjI n z q) =
    ((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q) := by
  apply List.filter_congr
  intro z hzb
  cases ha : l.any (fun q => adjI n z q) with
  | false => simp
  | true => rw [hag.occ (near hl hzb ha)]

/-- On a list of points of Z, X and Y agree on "trapped on turn t". -/
theorem trapped_l (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {l : List Nat}
    (hl : ∀ r, r ∈ l → Z r) (t : Nat) : trappedOnTurn X l t = trappedOnTurn Y l t := by
  unfold trappedOnTurn
  rw [noLib_l hag hwX hwY hl, adj_filter hag hl]
  have h1 : l.map (stampAt X) = l.map (stampAt Y) :=
    List.map_congr_left (fun a ha => hag.stamp (Or.inl (hl a ha)))
  have h2 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).map
      (stampAt X)) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).map
      (stampAt Y)) := by
    apply List.map_congr_left
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hany : l.any (fun q => adjI n a q) = true := by
      have := ha'.2
      simp only [Bool.and_eq_true] at this
      exact this.2
    exact hag.stamp (near hl ha'.1 hany)
  rw [h1, h2]

/-- The chain of a stone of Z or next to it: X and Y agree on its liberties. -/
theorem noLib_c (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : Z z ∨ Bd n Z z) {k : DKind} (hk : kindAt X z = some k) :
    noLibD X (componentD X z) = noLibD Y (componentD Y z) := by
  rcases chain_dich hag hwX hwY hzb hz hk with ⟨_, hno, hc⟩ | ⟨h1, h2⟩
  · rw [noLibD_congr Y (componentD Y z) (componentD X z) (fun q => (hc q).symm)]
    exact noLib_l hag hwX hwY (fun r hr => comp_in hno hr)
  · rw [h1, h2]

/-- ... and on "trapped on turn t". -/
theorem trapped_c (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : Z z ∨ Bd n Z z) {k : DKind} (hk : kindAt X z = some k) (t : Nat) :
    trappedOnTurn X (componentD X z) t = trappedOnTurn Y (componentD Y z) t := by
  rcases chain_dich hag hwX hwY hzb hz hk with ⟨_, hno, hc⟩ | ⟨h1, h2⟩
  · rw [trappedOnTurn_congr Y (componentD Y z) (componentD X z) t (fun q => (hc q).symm)]
    exact trapped_l hag hwX hwY (fun r hr => comp_in hno hr) t
  · unfold trappedOnTurn
    rw [h1, h2]
    rfl

end

/-! ### A q-stone read as a stone of one color -/

theorem rk_get (D : Display n) (z q : Nat) (k : DKind) :
    (replaceKind D z k).get q = if q = z then (D.get z).map (fun cc => (k, cc.2)) else D.get q := by
  by_cases hq : q = z
  · rw [if_pos hq, hq]
    unfold replaceKind
    by_cases hz : z < D.cells.size
    · exact get_set_self D z _ hz
    · have h1 : (D.set z ((D.get z).map fun c => (k, c.2))) = D := by
        unfold Display.set
        simp only [Array.setIfInBounds, hz, dite_false]
      rw [h1]
      have h2 : D.get z = none := by
        unfold Display.get
        simp [Array.getD, hz]
      rw [h2]
      rfl
  · rw [if_neg hq]
    unfold replaceKind
    exact get_set_ne D z q _ hq

theorem rk_kind_self {D : Display n} {z : Nat} {k k0 : DKind} (h : kindAt D z = some k0) :
    kindAt (replaceKind D z k) z = some k := by
  unfold kindAt at h ⊢
  rw [rk_get D z z k, if_pos rfl]
  cases hg : D.get z with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some c => rfl

theorem rk_kind_ne (D : Display n) {z q : Nat} (k : DKind) (hq : q ≠ z) :
    kindAt (replaceKind D z k) q = kindAt D q := by
  unfold kindAt
  rw [rk_get D z q k, if_neg hq]

theorem rk_occ (D : Display n) (z q : Nat) (k : DKind) :
    occD (replaceKind D z k) q = occD D q := by
  unfold occD
  rw [rk_get D z q k]
  by_cases hq : q = z
  · rw [if_pos hq, hq]
    cases D.get z <;> rfl
  · rw [if_neg hq]

section
variable {X Y : Display n} {Z : Nat → Prop}

theorem rk_agree (hag : GetAgree X Y Z) {z : Nat} (hz : Z z) (k : DKind) :
    GetAgree (replaceKind X z k) (replaceKind Y z k) Z := by
  intro q hq
  rw [rk_get X z q k, rk_get Y z q k]
  by_cases h : q = z
  · rw [if_pos h, if_pos h, hag z (Or.inl hz)]
  · rw [if_neg h, if_neg h]
    exact hag q hq

/-- Reading a q-stone of Z as a stone keeps the wall. -/
theorem rk_wall (hw : WallL X Z) {z : Nat} (hz : Z z) (hzr : kindAt X z = some .r) (k : DKind) :
    WallL (replaceKind X z k) Z := by
  intro u v hu hvb hadj hv
  have hvz : v ≠ z := fun h => hv (h ▸ hz)
  rcases hw u v hu hvb hadj hv with ⟨hvw, hlib⟩
  refine ⟨by rw [rk_kind_ne X k hvz]; exact hvw, ?_⟩
  rcases (noLibD_eq_false_iff X _).mp hlib with ⟨q, hqb, hqe, r, hr, hqr⟩
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (replaceKind X z k) v :=
    componentD_transport_rel X _ .w v hvw (fun m hm => by
      have hmk := componentD_kind X v .w hvw m hm
      have hmz : m ≠ z := by intro h; rw [h, hzr] at hmk; exact absurd hmk (by decide)
      rw [rk_kind_ne X k hmz]; exact hmk)
  exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, by rw [rk_occ]; exact hqe, r, hsub r hr, hqr⟩

/-- "Trapped by c on turn t": the same on X and on Y, for a stone of Z or next to it. -/
theorem stb_agree (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : Z z ∨ Bd n Z z) (c : DKind) (t : Nat) :
    stoneTrappedBy X z c t = stoneTrappedBy Y z c t := by
  have hky := hag.kind hz
  unfold stoneTrappedBy
  cases hkx : kindAt X z with
  | none => rw [hkx] at hky; rw [← hky]
  | some k =>
    rw [hkx] at hky
    rw [← hky]
    cases k with
    | r =>
      have hzZ : Z z := by
        rcases hz with h | h
        · exact h
        · rw [(bd_wall hwX h).1] at hkx; exact absurd hkx (by decide)
      exact trapped_c (rk_agree hag hzZ c.opp) (rk_wall hwX hzZ hkx c.opp)
        (rk_wall hwY hzZ (by rw [← hky]) c.opp) hzb (Or.inl hzZ) (rk_kind_self hkx) t
    | b =>
      simp only []
      split
      · exact trapped_c hag hwX hwY hzb hz hkx t
      · rfl
    | w =>
      simp only []
      split
      · exact trapped_c hag hwX hwY hzb hz hkx t
      · rfl

/-- "Trapped by c" (on any turn): the same on X and on Y. -/
theorem st_agree (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : Z z ∨ Bd n Z z) (c : DKind) :
    stoneTrapped X z c = stoneTrapped Y z c := by
  have hky := hag.kind hz
  unfold stoneTrapped
  cases hkx : kindAt X z with
  | none => rw [hkx] at hky; rw [← hky]
  | some k =>
    rw [hkx] at hky
    rw [← hky]
    cases k with
    | r =>
      have hzZ : Z z := by
        rcases hz with h | h
        · exact h
        · rw [(bd_wall hwX h).1] at hkx; exact absurd hkx (by decide)
      exact noLib_c (rk_agree hag hzZ c.opp) (rk_wall hwX hzZ hkx c.opp)
        (rk_wall hwY hzZ (by rw [← hky]) c.opp) hzb (Or.inl hzZ) (rk_kind_self hkx)
    | b =>
      simp only []
      split
      · exact noLib_c hag hwX hwY hzb hz hkx
      · rfl
    | w =>
      simp only []
      split
      · exact noLib_c hag hwX hwY hzb hz hkx
      · rfl

end

/-! ### The capture test, read on X and on Y -/

section
variable {X Y : Display n} {Z : Nat → Prop}

/-- A point next to a q-stone of Z, for a stone of Z: in Z or next to it. -/
theorem near1 {r z : Nat} (hr : Z r) (hzb : z ∈ allIdx n) (h : adjI n z r = true) :
    Z z ∨ Bd n Z z := by
  by_cases hz : Z z
  · exact Or.inl hz
  · exact Or.inr ⟨hz, hzb, r, hr, h⟩

/-- The part of Condition 2 that reads the chain of z. -/
theorem dc_agree (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : Z z ∨ Bd n Z z) {k : DKind} (hk : kindAt X z = some k)
    (l : List Nat) :
    (!((componentD X z).all l.contains && l.all (componentD X z).contains) &&
      noLibD X (componentD X z)) =
    (!((componentD Y z).all l.contains && l.all (componentD Y z).contains) &&
      noLibD Y (componentD Y z)) := by
  rcases chain_dich hag hwX hwY hzb hz hk with ⟨_, hno, hc⟩ | ⟨h1, h2⟩
  · rw [all_congr_mem (componentD X z) (componentD Y z) l.contains hc,
      all_pw (fun x _ => contains_congr_mem (componentD X z) (componentD Y z) x hc),
      noLibD_congr Y (componentD Y z) (componentD X z) (fun q => (hc q).symm),
      noLib_l hag hwX hwY (fun r hr => comp_in hno hr)]
  · rw [h1, h2]
    simp

/-- The part of Condition 5 that reads the chain of z. -/
theorem c5_agree (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : Z z ∨ Bd n Z z) {k : DKind} (hk : kindAt X z = some k) (t : Nat) :
    (!(trappedOnTurn X (componentD X z) t &&
      !((componentD X z).any fun q => stampAt X q == t && kindAt X q != some .r))) =
    (!(trappedOnTurn Y (componentD Y z) t &&
      !((componentD Y z).any fun q => stampAt Y q == t && kindAt Y q != some .r))) := by
  rw [trapped_c hag hwX hwY hzb hz hk t]
  rcases chain_dich hag hwX hwY hzb hz hk with ⟨_, hno, hc⟩ | ⟨_, h2⟩
  · rw [any_congr_mem (componentD X z) (componentD Y z) _ hc]
    rw [any_pw (fun q hq => by
      have hqZ : Z q := comp_in hno ((hc q).mpr hq)
      rw [hag.stamp (Or.inl hqZ), hag.kind (Or.inl hqZ)])]
  · have : trappedOnTurn Y (componentD Y z) t = false := by
      unfold trappedOnTurn; rw [h2]; rfl
    rw [this]
    rfl

/-- **The capture test of a list of points of Z is the same on X and on Y.** -/
theorem isCaptured_agree (hag : GetAgree X Y Z) (hwX : WallL X Z) (hwY : WallL Y Z)
    {l : List Nat} (hl : ∀ r, r ∈ l → Z r) (c : DKind) (t : Nat) :
    isCaptured X l c t = isCaptured Y l c t := by
  unfold isCaptured isCapturedOT residualCap
  have hT := trapped_l hag hwX hwY hl t
  have hN := noLib_l hag hwX hwY hl
  have hA := adj_filter hag hl
  -- the q-stones next to l
  have hR : ((allIdx n).filter fun z => kindAt X z == some .r && l.any fun q => adjI n z q) =
      ((allIdx n).filter fun z => kindAt Y z == some .r && l.any fun q => adjI n z q) := by
    apply List.filter_congr
    intro z hzb
    cases ha : l.any (fun q => adjI n z q) with
    | false => simp
    | true => rw [hag.kind (near hl hzb ha)]
  -- Condition 2
  have h2 : (((allIdx n).filter fun z => kindAt Y z == some .r && l.any fun q => adjI n z q).all
      fun r => (allIdx n).all fun z =>
        !(adjI n z r && (kindAt X z == some .b || kindAt X z == some .w) &&
          (!((componentD X z).all l.contains && l.all (componentD X z).contains) &&
            noLibD X (componentD X z) && kindAt X z != some c))) =
      (((allIdx n).filter fun z => kindAt Y z == some .r && l.any fun q => adjI n z q).all
      fun r => (allIdx n).all fun z =>
        !(adjI n z r && (kindAt Y z == some .b || kindAt Y z == some .w) &&
          (!((componentD Y z).all l.contains && l.all (componentD Y z).contains) &&
            noLibD Y (componentD Y z) && kindAt Y z != some c))) := by
    apply all_pw
    intro r hr
    have hr' := List.mem_filter.mp hr
    have hrr : kindAt Y r = some .r ∧ l.any (fun q => adjI n r q) = true := by
      have := hr'.2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this
    have hrZ : Z r := by
      rcases near hl hr'.1 hrr.2 with h | h
      · exact h
      · have hY : WallL Y Z := hwY
        rw [(bd_wall hY h).1] at hrr; exact absurd hrr.1 (by decide)
    apply all_pw
    intro z hzb
    cases hadj : adjI n z r with
    | false => simp
    | true =>
      have hz := near1 hrZ hzb hadj
      have hky := hag.kind hz
      cases hkx : kindAt X z with
      | none => rw [hkx] at hky; rw [← hky]; simp
      | some k =>
        rw [hkx] at hky
        rw [← hky]
        have hd := dc_agree hag hwX hwY hzb hz hkx l
        simp only [Bool.true_and]
        rw [Bool.and_assoc, Bool.and_assoc, ← Bool.and_assoc (!_), hd, Bool.and_assoc]
  -- Conditions 3a and 4, and 5
  have h3 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt X z == some c.opp || kindAt X z == some .r) && stoneTrappedBy X z c t)) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt Y z == some c.opp || kindAt Y z == some .r) && stoneTrappedBy Y z c t)) := by
    apply all_pw
    intro z hz
    have hz' := List.mem_filter.mp hz
    have hany : l.any (fun q => adjI n z q) = true := by
      have := hz'.2
      simp only [Bool.and_eq_true] at this
      exact this.2
    have hzn := near hl hz'.1 hany
    rw [hag.kind hzn, stb_agree hag hwX hwY hz'.1 hzn c t]
  have h4 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt X z == some c.opp || kindAt X z == some .r) && stoneTrapped X z c)) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt Y z == some c.opp || kindAt Y z == some .r) && stoneTrapped Y z c)) := by
    apply all_pw
    intro z hz
    have hz' := List.mem_filter.mp hz
    have hany : l.any (fun q => adjI n z q) = true := by
      have := hz'.2
      simp only [Bool.and_eq_true] at this
      exact this.2
    have hzn := near hl hz'.1 hany
    rw [hag.kind hzn, st_agree hag hwX hwY hz'.1 hzn c]
  have h5 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !(trappedOnTurn X (componentD X z) t &&
        !((componentD X z).any fun q => stampAt X q == t && kindAt X q != some .r))) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !(trappedOnTurn Y (componentD Y z) t &&
        !((componentD Y z).any fun q => stampAt Y q == t && kindAt Y q != some .r))) := by
    apply all_pw
    intro z hz
    have hz' := List.mem_filter.mp hz
    have hzo : occD Y z = true ∧ l.any (fun q => adjI n z q) = true := by
      have := hz'.2
      simp only [Bool.and_eq_true] at this
      exact ⟨this.1.1, this.2⟩
    have hzn := near hl hz'.1 hzo.2
    have hox : occD X z = true := by rw [hag.occ hzn]; exact hzo.1
    cases hkx : kindAt X z with
    | none => rw [occ_false_of_kind hkx] at hox; exact absurd hox (by simp)
    | some k => exact c5_agree hag hwX hwY hz'.1 hzn hkx t
  have hS : l.all (fun q => stampAt X q != t) = l.all (fun q => stampAt Y q != t) :=
    all_pw (fun q hq => by rw [hag.stamp (Or.inl (hl q hq))])
  simp only []
  rw [hT, hN, hA, hR, h2, h3, h4, h5, hS]

end

/-! ### A frozen zone -/

/-- Z is frozen on D: no empty point; no chain of it is captured at any reading of the turn; no
    q-group of it decoheres. -/
structure Frozen (D : Display n) (Z : Nat → Prop) : Prop where
  board : ∀ x, Z x → x ∈ allIdx n
  full : ∀ x, Z x → occD D x = true
  stand : ∀ x k, Z x → kindAt D x = some k → k ≠ .r → ∀ t, isCaptured D (componentD D x) k t = false
  nodeco : ∀ x c, Z x → ¬ Deco D x c

section
variable {X D : Display n} {Z : Nat → Prop}

/-- No stone of Z is in a captured set of a round. -/
theorem frz_not_cap (hag : GetAgree X D Z) (hwX : WallL X Z) (hwD : WallL D Z) (hF : Frozen D Z)
    {x : Nat} (hx : Z x) (t : Nat) {k' : DKind} (hk' : k' ≠ .r) : x ∉ capturedOf X t k' := by
  intro hm
  rcases (mem_capturedOf X t k' x).mp hm with ⟨p, hpb, hkp, hcap, hxp⟩
  have hxk : kindAt X x = some k' := componentD_kind X p k' hkp x hxp
  have hxb := hF.board x hx
  have hcx : isCaptured X (componentD X x) k' t = true := by
    rw [isCaptured_congr X (componentD X x) (componentD X p) k' t
      (componentD_eq_mem X p x k' hpb hkp hxp)]
    exact hcap
  rcases chain_dich hag hwX hwD hxb (Or.inl hx) hxk with ⟨_, hno, hc⟩ | ⟨h1, _⟩
  · rw [isCaptured_agree hag hwX hwD (fun r hr => comp_in hno hr) k' t,
      isCaptured_congr D (componentD X x) (componentD D x) k' t hc] at hcx
    have hkD : kindAt D x = some k' := by rw [← hag.kind (Or.inl hx)]; exact hxk
    rw [hF.stand x k' hx hkD hk' t] at hcx
    exact absurd hcx (by simp)
  · have := noLibD_of_isCaptured hcx
    rw [h1] at this
    exact absurd this (by simp)

/-- **One round.** Z and the points next to it keep their cells. -/
theorem round_frz (hag : GetAgree X D Z) (hwX : WallL X Z) (hwD : WallL D Z) (hF : Frozen D Z)
    (t : Nat) : ∀ q, Z q ∨ Bd n Z q → (basicCap X t).get q = X.get q := by
  -- nothing next to a point of Z is captured
  have hnc : ∀ y, Z y ∨ Bd n Z y → ∀ k', k' ≠ .r → y ∉ capturedOf X t k' := by
    intro y hy k' hk'
    rcases hy with hy | hy
    · exact frz_not_cap hag hwX hwD hF hy t hk'
    · exact not_captured_of_lib (bd_wall hwX hy).1 (bd_wall hwX hy).2 t k'
  intro q hq
  have hqb : q ∈ allIdx n := by
    rcases hq with h | h
    · exact hF.board q h
    · exact h.2.1
  have hql : q < n*n := mem_allIdx.mp hqb
  rcases basicCap_cases X t q hql with ⟨hc, _⟩ | ⟨hr, ⟨y, hy, hadj⟩, _⟩ | ⟨hr, ⟨y, hy, hadj⟩, _⟩ | hg
  · rcases hc with h | h
    · exact absurd h (hnc q hq .b (by decide))
    · exact absurd h (hnc q hq .w (by decide))
  · have hqZ : Z q := by
      rcases hq with h | h
      · exact h
      · rw [(bd_wall hwX h).1] at hr; exact absurd hr (by decide)
    exact absurd hy (hnc y (near1 hqZ (cap_board hy) (adjI_symm hadj)) .w (by decide))
  · have hqZ : Z q := by
      rcases hq with h | h
      · exact h
      · rw [(bd_wall hwX h).1] at hr; exact absurd hr (by decide)
    exact absurd hy (hnc y (near1 hqZ (cap_board hy) (adjI_symm hadj)) .b (by decide))
  · exact hg

/-- After a round: the agreement and the wall. -/
theorem round_inv (hag : GetAgree X D Z) (hwX : WallL X Z) (hwD : WallL D Z) (hF : Frozen D Z)
    (t : Nat) : GetAgree (basicCap X t) D Z ∧ WallL (basicCap X t) Z := by
  have hr := round_frz hag hwX hwD hF t
  refine ⟨fun q hq => (hr q hq).trans (hag q hq), ?_⟩
  intro u v hu hvb hadj hv
  have hbd : Bd n Z v := ⟨hv, hvb, u, hu, hadj⟩
  rcases hwX u v hu hvb hadj hv with ⟨hvw, hlib⟩
  refine ⟨by rw [kind_of_get (hr v (Or.inr hbd))]; exact hvw, ?_⟩
  exact lib_stays X t v hvb hvw (by decide) hlib

/-- The capture fixpoint. -/
theorem capFix_frz (hwD : WallL D Z) (hF : Frozen D Z) (fuel : Nat) :
    ∀ (X : Display n) (t : Nat), GetAgree X D Z → WallL X Z →
    GetAgree (capFix fuel X t) D Z ∧ WallL (capFix fuel X t) Z := by
  induction fuel with
  | zero => intro X t hag hw; exact ⟨hag, hw⟩
  | succ f ih =>
    intro X t hag hw
    simp only [capFix]
    split
    · exact ⟨hag, hw⟩
    · have h1 := round_inv hag hw hwD hF t
      exact ih _ t h1.1 h1.2

/-- The stages. -/
theorem stages_frz (hwD : WallL D Z) (hF : Frozen D Z) (fuel : Nat) :
    ∀ (X : Display n) (t : Nat), GetAgree X D Z → WallL X Z →
    GetAgree (stages fuel X t) D Z ∧ WallL (stages fuel X t) Z := by
  induction fuel with
  | zero => intro X t hag hw; exact ⟨hag, hw⟩
  | succ f ih =>
    intro X t hag hw
    simp only [stages]
    split
    · exact ⟨hag, hw⟩
    · have h1 := capFix_frz hwD hF (n*n+1) X t hag hw
      split
      · exact ⟨hag, hw⟩
      · exact ih _ (t - 1) h1.1 h1.2

/-- Black's stone at an empty point j: Z and the points next to it stay, the wall chains keep a
    liberty when they had one besides j. -/
theorem placed_frz (hag : GetAgree X D Z) (hwX : WallL X Z) (hF : Frozen D Z) (t : Nat) {j : Nat}
    (hje : kindAt X j = none)
    (hlib : ∀ u v, Z u → v ∈ allIdx n → adjI n v u = true → ¬ Z v →
      ∃ q, q ≠ j ∧ q ∈ allIdx n ∧ occD X q = false ∧ ∃ r, r ∈ componentD X v ∧ adjI n q r = true) :
    GetAgree (placedT X t .b j) D Z ∧ WallL (placedT X t .b j) Z := by
  have hjn : ¬ (Z j ∨ Bd n Z j) := by
    rintro (h | h)
    · have h1 := hF.full j h
      rw [← hag.occ (Or.inl h), occ_false_of_kind hje] at h1
      exact absurd h1 (by simp)
    · rw [(bd_wall hwX h).1] at hje; exact absurd hje (by simp)
  have hne : ∀ q, Z q ∨ Bd n Z q → q ≠ j := fun q hq h => hjn (h ▸ hq)
  refine ⟨fun q hq => (pT_get_ne X t .b j q (hne q hq)).trans (hag q hq), ?_⟩
  intro u v hu hvb hadj hv
  have hbd : Bd n Z v := ⟨hv, hvb, u, hu, hadj⟩
  have hvw := (hwX u v hu hvb hadj hv).1
  refine ⟨by rw [pT_kind_ne X t .b j v (hne v (Or.inr hbd))]; exact hvw, ?_⟩
  rcases hlib u v hu hvb hadj hv with ⟨q, hqj, hqb, hqe, r, hr, hqr⟩
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (placedT X t .b j) v :=
    componentD_transport_rel X _ .w v hvw (fun m hm => by
      have hmk := componentD_kind X v .w hvw m hm
      have hmj : m ≠ j := by intro h; rw [h, hje] at hmk; exact absurd hmk (by simp)
      rw [pT_kind_ne X t .b j m hmj]; exact hmk)
  exact (noLibD_eq_false_iff _ _).mpr
    ⟨q, hqb, by rw [pT_occ_ne X t .b j q hqj]; exact hqe, r, hsub r hr, hqr⟩

/-- No q-group of Z decoheres on X. -/
theorem frz_no_deco (hag : GetAgree X D Z) (hwX : WallL X Z) (hwD : WallL D Z) (hF : Frozen D Z)
    {x : Nat} (hx : Z x) (c : DKind) : ¬ Deco X x c := by
  intro ⟨hxr, hnl, ⟨y0, z0, hy0, hz0b, hadj0, hz0⟩, hall⟩
  have hxb := hF.board x hx
  rcases chain_dich hag hwX hwD hxb (Or.inl hx) hxr with ⟨_, hno, hc⟩ | ⟨h1, _⟩
  · apply hF.nodeco x c hx
    refine ⟨by rw [← hag.kind (Or.inl hx)]; exact hxr, ?_, ?_, ?_⟩
    · rw [noLibD_congr D (componentD D x) (componentD X x) (fun q => (hc q).symm),
        ← noLib_l hag hwX hwD (fun r hr => comp_in hno hr)]
      exact hnl
    · have hy0Z : Z y0 := comp_in hno hy0
      exact ⟨y0, z0, (hc y0).mp hy0, hz0b, hadj0,
        by rw [← hag.kind (near1 hy0Z hz0b hadj0)]; exact hz0⟩
    · intro y z hy hzb hadj hzr
      have hyX : y ∈ componentD X x := (hc y).mpr hy
      have hyZ : Z y := comp_in hno hyX
      have hz := near1 hyZ hzb hadj
      have hzr' : kindAt X z ≠ some .r := by rw [hag.kind hz]; exact hzr
      rcases hall y z hyX hzb hadj hzr' with ⟨hzc, hzl⟩
      refine ⟨by rw [← hag.kind hz]; exact hzc, ?_⟩
      rw [← noLib_c hag hwX hwD hzb hz hzc]
      exact hzl
  · rw [h1] at hnl; exact absurd hnl (by simp)

/-- The decoherence leaves Z and the points next to it, and the wall. -/
theorem deco_frz (hwfX : WFD X) (hag : GetAgree X D Z) (hwX : WallL X Z) (hwD : WallL D Z)
    (hF : Frozen D Z) : GetAgree (decohere X) D Z ∧ WallL (decohere X) Z := by
  have hget : ∀ q, Z q ∨ Bd n Z q → (decohere X).get q = X.get q := by
    intro q hq
    rw [get_deco hwfX q]
    have hnb : ¬ Deco X q .b := by
      rcases hq with h | h
      · exact frz_no_deco hag hwX hwD hF h .b
      · intro hd; have h2 := hd.1; rw [(bd_wall hwX h).1] at h2; exact absurd h2 (by decide)
    have hnw : ¬ Deco X q .w := by
      rcases hq with h | h
      · exact frz_no_deco hag hwX hwD hF h .w
      · intro hd; have h2 := hd.1; rw [(bd_wall hwX h).1] at h2; exact absurd h2 (by decide)
    rw [if_neg hnb, if_neg hnw]
  refine ⟨fun q hq => (hget q hq).trans (hag q hq), ?_⟩
  intro u v hu hvb hadj hv
  have hbd : Bd n Z v := ⟨hv, hvb, u, hu, hadj⟩
  rcases hwX u v hu hvb hadj hv with ⟨hvw, hlib⟩
  refine ⟨by rw [kind_of_get (hget v (Or.inr hbd))]; exact hvw, ?_⟩
  rcases (noLibD_eq_false_iff X _).mp hlib with ⟨q, hqb, hqe, r, hr, hqr⟩
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (decohere X) v :=
    componentD_transport_rel X _ .w v hvw (fun m hm => by
      have hmk := componentD_kind X v .w hvw m hm
      rw [kind_deco_ne_r hwfX (by rw [hmk]; decide)]; exact hmk)
  exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, by rw [occ_deco hwfX]; exact hqe, r, hsub r hr, hqr⟩

end

/-! ### A turn of Black alone, and the run -/

section
variable {X D : Display n} {Z : Nat → Prop}

/-- **One turn** of Black alone (a stone at an empty point, or a pass), the decoherence included. -/
theorem turn_frz (hwfX : WFD X) (hag : GetAgree X D Z) (hwX : WallL X Z) (hwD : WallL D Z)
    (hF : Frozen D Z)
    (hlib2 : ∀ u v, Z u → v ∈ allIdx n → adjI n v u = true → ¬ Z v →
      ∃ q1 q2, q1 ≠ q2 ∧ q1 ∈ allIdx n ∧ q2 ∈ allIdx n ∧ occD X q1 = false ∧ occD X q2 = false ∧
        (∃ r, r ∈ componentD X v ∧ adjI n q1 r = true) ∧ (∃ r, r ∈ componentD X v ∧ adjI n q2 r = true))
    (t : Nat) (m : Option Nat) (hm : ∀ j, m = some j → kindAt X j = none) :
    GetAgree (decohere (resolveTurn X t m none)) D Z ∧ WallL (decohere (resolveTurn X t m none)) Z := by
  have hP : GetAgree (placeJoint X t m none) D Z ∧ WallL (placeJoint X t m none) Z := by
    cases m with
    | none => exact ⟨hag, hwX⟩
    | some j =>
      rw [placeJoint_left]
      refine placed_frz hag hwX hF t (hm j rfl) ?_
      intro u v hu hvb hadj hv
      rcases hlib2 u v hu hvb hadj hv with ⟨q1, q2, h12, hb1, hb2, ho1, ho2, h1, h2⟩
      by_cases hq : q1 = j
      · exact ⟨q2, fun h => h12 (hq.trans h.symm), hb2, ho2, h2⟩
      · exact ⟨q1, hq, hb1, ho1, h1⟩
  have hS := stages_frz hwD hF (t+1) _ t hP.1 hP.2
  have hwR : WFD (resolveTurn X t m none) := resolveTurn_wfd X t m none hwfX
  exact deco_frz hwR hS.1 hS.2 hwD hF

end

section
variable {D : Display n} {A : Nat → Bool} {HA : Nat → Nat}

/-- Along Black's run, the wall of a zone of D: white stones of A, each chain with two liberties. -/
theorem binv_wall {X : Display n} {t : Nat} {p0 : Nat}
    (h : BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) X t) {u v : Nat}
    (hu : Reg n (Sw A D) p0 u) (hvb : v ∈ allIdx n) (hadj : adjI n v u = true)
    (hv : ¬ Reg n (Sw A D) p0 v) :
    kindAt X v = some .w ∧
    ∃ q1 q2, q1 ≠ q2 ∧ q1 ∈ allIdx n ∧ q2 ∈ allIdx n ∧ occD X q1 = false ∧ occD X q2 = false ∧
      (∃ r, r ∈ componentD X v ∧ adjI n q1 r = true) ∧ (∃ r, r ∈ componentD X v ∧ adjI n q2 r = true) := by
  have hS := reg_out hu hvb hadj hv
  have hSA : A v = true := by
    simp only [Sw, Bool.and_eq_true] at hS
    exact hS.1
  have hAZ : ∀ x, Reg n (Sw A D) (n*n) x → A x = false := fun x hx =>
    absurd (reg_start hx).board (fun h' => Nat.lt_irrefl _ (mem_allIdx.mp h'))
  have hvw := h.sw v hS
  exact ⟨hvw, (wall_libs h.alive hAZ hSA hvw).1⟩

theorem binv_walll {X : Display n} {t : Nat} {p0 : Nat}
    (h : BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) X t) : WallL X (Reg n (Sw A D) p0) := by
  intro u v hu hvb hadj hv
  rcases binv_wall h hu hvb hadj hv with ⟨hvw, q1, _, _, hb1, _, ho1, _, ⟨r, hr, hqr⟩, _⟩
  exact ⟨hvw, (noLibD_eq_false_iff _ _).mpr ⟨q1, hb1, ho1, r, hr, hqr⟩⟩

/-- **A frozen zone stays.** D: the position of the count; A an alive set of White; the zone of p0,
    cut by the white stones of A, frozen on D. Whatever Black plays alone (the app's turns), every point
    of the zone and every point next to it keeps its cell. -/
theorem frozen_run (hwD : WFD D) (hA : Alive (swapD D) A HA) {t : Nat} (ht : 0 < t)
    (hst : StampsBelow D t) {p0 : Nat} (hF : Frozen D (Reg n (Sw A D) p0))
    (ms : List (Option Nat)) (hL : AppBLegal D t ms) :
    GetAgree (appBlackRun D t ms) D (Reg n (Sw A D) p0) := by
  have hSA : ∀ v, Sw A D v = true → A v = true := by
    intro v hv
    simp only [Sw, Bool.and_eq_true] at hv
    exact hv.1
  have hSw : ∀ v, Sw A D v = true → kindAt D v = some .w := by
    intro v hv
    simp only [Sw, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have hAZ : ∀ x, Reg n (Sw A D) (n*n) x → A x = false := fun x hx =>
    absurd (reg_start hx).board (fun h' => Nat.lt_irrefl _ (mem_allIdx.mp h'))
  have h0 : BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) D t :=
    ⟨hwD, ht, hst, hA, hSw, fun _ hx =>
      absurd (reg_start hx).board (fun h' => Nat.lt_irrefl _ (mem_allIdx.mp h'))⟩
  have hwallD : WallL D (Reg n (Sw A D) p0) := binv_walll h0
  have key : ∀ (ms : List (Option Nat)) (X : Display n) (t' : Nat),
      BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) X t' → GetAgree X D (Reg n (Sw A D) p0) →
      AppBLegal X t' ms → GetAgree (appBlackRun X t' ms) D (Reg n (Sw A D) p0) := by
    intro ms
    induction ms with
    | nil => intro X t' _ hag _; exact hag
    | cons m ms ih =>
      intro X t' h hag hL'
      have hm : ∀ j, m = some j → j ∈ allIdx n ∧ kindAt (swapD X) j = none := fun j hj =>
        ⟨(hL'.1 j hj).1, by rw [kindAt_swapD, (hL'.1 j hj).2]; rfl⟩
      have h1 := BInv.deco (h.step hAZ hSA m hm)
      have hT := turn_frz h.wf hag (binv_walll h) hwallD hF
        (fun u v hu hvb hadj hv => (binv_wall h hu hvb hadj hv).2) t' m
        (fun j hj => (hL'.1 j hj).2)
      exact ih _ (t'+1) h1 hT.1 hL'.2
  exact key ms D t h0 (fun _ _ => rfl) hL

end


/-! ### Counting with Bool predicates -/

open Classical in
/-- The Bool test of a predicate, as `card` and `area` read it. -/
noncomputable def cb (P : Nat → Prop) : Nat → Bool := fun x => decide (P x)

theorem cb_true (P : Nat → Prop) (x : Nat) : cb P x = true ↔ P x := by
  unfold cb
  simp

theorem card_cb (P : Nat → Prop) : card n P = ((allIdx n).filter (cb P)).length := rfl

theorem area_cb (X : Display n) (c : DKind) :
    area X c = ((allIdx n).filter (cb fun x => Counts X c x)).length := rfl

theorem len_cons (f : Nat → Bool) (a : Nat) (t : List Nat) :
    ((a :: t).filter f).length = (t.filter f).length + (if f a = true then 1 else 0) := by
  cases hf : f a
  · rw [List.filter_cons_of_neg (by simp [hf])]; simp
  · rw [List.filter_cons_of_pos hf]; simp

theorem len_or {l : List Nat} {f g h : Nat → Bool}
    (H : ∀ x, x ∈ l → h x = true → f x = true ∨ g x = true) :
    (l.filter h).length ≤ (l.filter f).length + (l.filter g).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have iht := ih (fun x hx => H x (List.mem_cons_of_mem a hx))
    have Ha := H a (List.mem_cons_self a t)
    rw [len_cons h, len_cons f, len_cons g]
    cases hh : h a <;> cases hf : f a <;> cases hg : g a <;> simp only [hh, hf, hg] at Ha ⊢ <;>
      simp at Ha ⊢ <;> omega

theorem len_split {l : List Nat} {f g h : Nat → Bool}
    (H : ∀ x, x ∈ l → (h x = true ↔ f x = true ∨ g x = true))
    (Hd : ∀ x, x ∈ l → ¬ (f x = true ∧ g x = true)) :
    (l.filter h).length = (l.filter f).length + (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have iht := ih (fun x hx => H x (List.mem_cons_of_mem a hx))
      (fun x hx => Hd x (List.mem_cons_of_mem a hx))
    have Ha := H a (List.mem_cons_self a t)
    have Hda := Hd a (List.mem_cons_self a t)
    rw [len_cons h, len_cons f, len_cons g]
    cases hh : h a <;> cases hf : f a <;> cases hg : g a <;> simp only [hh, hf, hg] at Ha Hda ⊢ <;>
      simp at Ha Hda ⊢ <;> omega

theorem len_compl {l : List Nat} {f g : Nat → Bool} (H : ∀ x, x ∈ l → (g x = true ↔ f x = false)) :
    (l.filter f).length + (l.filter g).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have iht := ih (fun x hx => H x (List.mem_cons_of_mem a hx))
    have Ha := H a (List.mem_cons_self a t)
    rw [len_cons f, len_cons g, List.length_cons]
    cases hf : f a <;> cases hg : g a <;> simp only [hf, hg] at Ha ⊢ <;> simp at Ha ⊢ <;> omega

/-! ### The score with frozen zones -/

open Classical in
theorem filter_or_le (l : List Nat) (P R : Nat → Prop) :
    (l.filter fun x => decide (P x ∨ R x)).length ≤
      (l.filter fun x => decide (P x)).length + (l.filter fun x => decide (R x)).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    by_cases hP : P a
    · by_cases hR : R a
      · rw [List.filter_cons_of_pos (by simp [hP]), List.filter_cons_of_pos (by simp [hP]),
          List.filter_cons_of_pos (by simp [hR])]
        simp only [List.length_cons]; omega
      · rw [List.filter_cons_of_pos (by simp [hP]), List.filter_cons_of_pos (by simp [hP]),
          List.filter_cons_of_neg (by simp [hR])]
        simp only [List.length_cons]; omega
    · by_cases hR : R a
      · rw [List.filter_cons_of_pos (by simp [hR]), List.filter_cons_of_neg (by simp [hP]),
          List.filter_cons_of_pos (by simp [hR])]
        simp only [List.length_cons]; omega
      · rw [List.filter_cons_of_neg (by simp [hP, hR]), List.filter_cons_of_neg (by simp [hP]),
          List.filter_cons_of_neg (by simp [hR])]
        exact ih

open Classical in
theorem filter_or_disj (l : List Nat) (P R : Nat → Prop) (h : ∀ x, ¬ (P x ∧ R x)) :
    (l.filter fun x => decide (P x ∨ R x)).length =
      (l.filter fun x => decide (P x)).length + (l.filter fun x => decide (R x)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hP : P a
    · have hR : ¬ R a := fun hR => h a ⟨hP, hR⟩
      rw [List.filter_cons_of_pos (by simp [hP]), List.filter_cons_of_pos (by simp [hP]),
        List.filter_cons_of_neg (by simp [hR])]
      simp only [List.length_cons]; omega
    · by_cases hR : R a
      · rw [List.filter_cons_of_pos (by simp [hR]), List.filter_cons_of_neg (by simp [hP]),
          List.filter_cons_of_pos (by simp [hR])]
        simp only [List.length_cons]; omega
      · rw [List.filter_cons_of_neg (by simp [hP, hR]), List.filter_cons_of_neg (by simp [hP]),
          List.filter_cons_of_neg (by simp [hR])]
        exact ih

section
variable {D : Display n} {A : Nat → Bool} {HA : Nat → Nat} {t : Nat} {ms : List (Option Nat)}

variable (hwD : WFD D) (hA : Alive (swapD D) A HA) (ht : 0 < t) (hst : StampsBelow D t)
  (hL : AppBLegal D t ms) {O Q : Nat → Prop}
  (hO1 : ∀ p q, O p → Reg n (Sw A D) p q → O q)
  (hQ1 : ∀ p q, Q p → Reg n (Sw A D) p q → Q q)
  (hQf : ∀ p, Q p → Frozen D (Reg n (Sw A D) p)) (hQz : ∀ p, Q p → Reg n (Sw A D) p p)
  (hO2 : ∀ p, Reg n (Sw A D) p p → (Open D (Sw A D) p ∨ ¬ CleanZ D (Reg n (Sw A D) p)) → O p ∨ Q p)

include hwD hA ht hst hL hQf in
/-- A point of a frozen zone keeps its cell along Black's run. -/
theorem q_get {x : Nat} (hx : Q x) (hxx : Reg n (Sw A D) x x) :
    (appBlackRun D t ms).get x = D.get x :=
  frozen_run hwD hA ht hst (hQf x hx) ms hL x (Or.inl hxx)

include hwD hA ht hst hL hQf hO2 in
/-- A black stone of the end lies in O, or is a black stone of D in a frozen zone. -/
theorem black_OQ {x : Nat} (hx : kindAt (endApp D t ms) x = some .b) :
    O x ∨ (Q x ∧ kindAt D x = some .b) := by
  have hB := binv_off hwD hA ht hst hL
  have hwP := hB.wf
  obtain ⟨hb, hsafe⟩ := end_b hwP hx
  have hxb : x ∈ allIdx n := by
    apply Classical.byContradiction
    intro h
    rw [SgoSolo.kind_oob hwP (fun h' => h (mem_allIdx.mpr h'))] at hb
    exact absurd hb (by simp)
  have hxS : Sw A D x = false := by
    cases h : Sw A D x with
    | false => rfl
    | true => rw [hB.sw x h] at hb; exact absurd hb (by decide)
  have hx0 : Reg n (Sw A D) x x := Reg.refl hxb hxS
  have hOQ : O x ∨ Q x := by
    by_cases hc : CleanZ D (Reg n (Sw A D) x)
    · exact hO2 x hx0 (Or.inl (noRobZ_app hwD hA t ht hst ms hL hc hb hsafe))
    · exact hO2 x hx0 (Or.inr hc)
  rcases hOQ with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    rw [← kind_of_get (q_get hwD hA ht hst hL hQf h hx0)]
    exact hb

/-- A point of the end that is no white stone of A: its zone. -/
theorem not_sw_end (hwD : WFD D) (hA : Alive (swapD D) A HA) (ht : 0 < t) (hst : StampsBelow D t)
    (hL : AppBLegal D t ms) {z : Nat} {k : DKind} (hk : k ≠ .w) (hz : kindAt (endApp D t ms) z = some k) :
    z ∈ allIdx n ∧ Sw A D z = false := by
  have hB := binv_off hwD hA ht hst hL
  have hwE : WFD (endApp D t ms) := end_wfd hB.wf
  constructor
  · apply Classical.byContradiction
    intro hn
    rw [SgoSolo.kind_oob hwE (fun h' => hn (mem_allIdx.mpr h'))] at hz
    exact absurd hz (by simp)
  · cases hS : Sw A D z with
    | false => rfl
    | true =>
      rw [sw_end hwD hA ht hst hL hS] at hz
      exact absurd (Option.some.inj hz).symm hk

include hwD hA ht hst hL hO1 hQ1 hQf hO2 in
/-- Every point that counts for Black at the end lies in O, or is a black stone of D in a frozen
    zone. -/
theorem counts_b_frz {x : Nat} (h : Counts (endApp D t ms) .b x) :
    O x ∨ (Q x ∧ kindAt D x = some .b) := by
  rcases h with h | ⟨hxe, ⟨y, z, hy, hadj, hz⟩, _⟩
  · exact black_OQ hwD hA ht hst hL hQf hO2 h
  · have hB := binv_off hwD hA ht hst hL
    have hwP := hB.wf
    have hyS : Reg n (Sw A D) x y := reg_mono (end_mono hwD hA ht hst hL) hy
    obtain ⟨hzb, hzS⟩ := not_sw_end hwD hA ht hst hL (by decide) hz
    have hxz : Reg n (Sw A D) x z := Reg.step hyS hzb hzS hadj
    rcases black_OQ hwD hA ht hst hL hQf hO2 hz with hO | ⟨hQ, _⟩
    · exact Or.inl (hO1 z x hO (reg_symm hxz))
    · -- x lies in the frozen zone of z; it was a stone of D, so a black stone of D
      have hQx : Q x := hQ1 z x hQ (reg_symm hxz)
      have hxx : Reg n (Sw A D) x x := reg_start hxz
      right
      refine ⟨hQx, ?_⟩
      have hfull := (hQf x hQx).full x hxx
      have hg := q_get hwD hA ht hst hL hQf hQx hxx
      have hoP : occD (appBlackRun D t ms) x = true := by rw [occ_of_get hg]; exact hfull
      have hxe' := hxe
      unfold endApp at hxe'
      rw [kind_end _ hwP] at hxe'
      by_cases hc : kindAt (appBlackRun D t ms) x = some .b ∧
          ¬ Safe (appBlackRun D t ms) (t + ms.length) x
      · rw [← kind_of_get hg]; exact hc.1
      · rw [if_neg hc] at hxe'
        rw [occ_false_of_kind hxe'] at hoP
        exact absurd hoP (by simp)

include hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 in
/-- Every board point outside O and the frozen zones counts for White at the end; so does every white
    stone of D in a frozen zone. -/
theorem counts_w_frz (hS : ∃ s, Sw A D s = true) {x : Nat} (hxb : x ∈ allIdx n)
    (hx : (¬ O x ∧ ¬ Q x) ∨ (Q x ∧ kindAt D x = some .w)) :
    Counts (endApp D t ms) .w x := by
  have hB := binv_off hwD hA ht hst hL
  have hwP := hB.wf
  rcases hx with ⟨hnO, hnQ⟩ | ⟨hQ, hw⟩
  · cases hSx : Sw A D x with
    | true => exact Or.inl (sw_end hwD hA ht hst hL hSx)
    | false =>
      have hx0 : Reg n (Sw A D) x x := Reg.refl hxb hSx
      have hcl : CleanZ D (Reg n (Sw A D) x) := Classical.byContradiction fun hc =>
        (hO2 x hx0 (Or.inr hc)).elim hnO hnQ
      have hcP := (binv_app hwD hA ht hst hL hcl).clean
      have hnb : ∀ z, Reg n (Sw A D) x z → kindAt (endApp D t ms) z ≠ some .b := fun z hz hzb =>
        (black_OQ hwD hA ht hst hL hQf hO2 hzb).elim (fun h => hnO (hO1 z x h (reg_symm hz)))
          (fun h => hnQ (hQ1 z x h.1 (reg_symm hz)))
      have hnr : ∀ z, Reg n (Sw A D) x z → kindAt (endApp D t ms) z ≠ some .r := fun z hz h =>
        (hcP z hz).1 ((end_ne_b hwP (by decide)).mp h)
      cases hk : kindAt (endApp D t ms) x with
      | some k =>
        cases k with
        | b => exact absurd hk (hnb x hx0)
        | w => exact Or.inl hk
        | r => exact absurd hk (hnr x hx0)
      | none =>
        refine Or.inr ⟨hk, ?_, ?_⟩
        · obtain ⟨s, hs⟩ := hS
          have hsw := sw_end hwD hA ht hst hL hs
          have hsb : s ∈ allIdx n := by
            apply Classical.byContradiction
            intro hn
            have hsP := hB.sw s hs
            rw [SgoSolo.kind_oob hwP (fun h' => hn (mem_allIdx.mpr h'))] at hsP
            exact absurd hsP (by simp)
          have hxo : occD (endApp D t ms) x = false := occ_false.mpr hk
          have hex : ∃ y z, Reg n (occD (endApp D t ms)) x y ∧ z ∈ allIdx n ∧ adjI n z y = true ∧
              occD (endApp D t ms) z = true := by
            apply Classical.byContradiction
            intro hno
            have hcl' : ∀ y z, Reg n (occD (endApp D t ms)) x y → z ∈ allIdx n → adjI n z y = true →
                Reg n (occD (endApp D t ms)) x z := by
              intro y z hy hzb hadj
              cases hoz : occD (endApp D t ms) z with
              | true => exact absurd ⟨y, z, hy, hzb, hadj, hoz⟩ hno
              | false => exact Reg.step hy hzb hoz hadj
            have h1 := reg_notS (board_conn (E := Reg n (occD (endApp D t ms)) x) hxb
              (Reg.refl hxb hxo) hcl' s hsb)
            rw [occ_false.mp h1] at hsw
            exact absurd hsw (by simp)
          obtain ⟨y, z, hy, hzb, hadj, hoz⟩ := hex
          refine ⟨y, z, hy, hadj, ?_⟩
          cases hSz : Sw A D z with
          | true => exact sw_end hwD hA ht hst hL hSz
          | false =>
            have hxz : Reg n (Sw A D) x z :=
              Reg.step (reg_mono (end_mono hwD hA ht hst hL) hy) hzb hSz hadj
            cases hkz : kindAt (endApp D t ms) z with
            | none => rw [occ_false.mpr hkz] at hoz; exact absurd hoz (by simp)
            | some k =>
              cases k with
              | b => exact absurd hkz (hnb z hxz)
              | w => rfl
              | r => exact absurd hkz (hnr z hxz)
        · intro ⟨y, z, hy, hadj, hz⟩
          obtain ⟨hzb, hzS⟩ := not_sw_end hwD hA ht hst hL (by decide) hz
          exact hnb z (Reg.step (reg_mono (end_mono hwD hA ht hst hL) hy) hzb hzS hadj) hz
  · -- a white stone of D in a frozen zone stays white
    left
    exact (end_ne_b hwP (k := .w) (by decide)).mpr
      (by rw [kind_of_get (q_get hwD hA ht hst hL hQf hQ (hQz x hQ))]; exact hw)

include hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 in
/-- **The score with frozen zones.** Black runs alone from D (the app's turns), then his stones that
    White alone could capture come off. Black's area is then at most the points of O and the black
    stones of D in the frozen zones; White's at least the points outside O and the frozen zones and
    the white stones of D in the frozen zones. -/
theorem score_frz (hS : ∃ s, Sw A D s = true) :
    area (endApp D t ms) .b ≤ card n O + card n (fun x => Q x ∧ kindAt D x = some .b) ∧
    n*n + card n (fun x => Q x ∧ kindAt D x = some .w) ≤
      area (endApp D t ms) .w + card n O + card n Q := by
  constructor
  · rw [area_cb, card_cb, card_cb]
    exact len_or (fun x _ hx => by
      rw [cb_true, cb_true]
      exact counts_b_frz hwD hA ht hst hL hO1 hQ1 hQf hO2 ((cb_true _ _).mp hx))
  · rw [area_cb, card_cb, card_cb, card_cb]
    have h2 : ((allIdx n).filter (cb fun x => (¬ O x ∧ ¬ Q x) ∨ (Q x ∧ kindAt D x = some .w))).length
        ≤ ((allIdx n).filter (cb fun x => Counts (endApp D t ms) .w x)).length :=
      filter_len_le (fun x hx h => (cb_true _ _).mpr
        (counts_w_frz hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hS hx ((cb_true _ _).mp h)))
    have h1 := len_split (l := allIdx n) (h := cb fun x => (¬ O x ∧ ¬ Q x) ∨ (Q x ∧ kindAt D x = some .w))
      (f := cb fun x => ¬ O x ∧ ¬ Q x) (g := cb fun x => Q x ∧ kindAt D x = some .w)
      (fun x _ => by rw [cb_true, cb_true, cb_true])
      (fun x _ h => by rw [cb_true, cb_true] at h; exact h.1.2 h.2.1)
    have h3 := len_compl (l := allIdx n) (f := cb fun x => O x ∨ Q x) (g := cb fun x => ¬ O x ∧ ¬ Q x)
      (fun x _ => by
        rw [cb_true]
        constructor
        · intro h
          cases hc : cb (fun x => O x ∨ Q x) x with
          | false => rfl
          | true => rw [cb_true] at hc; exact absurd hc (by rcases h with ⟨h1, h2⟩; intro h'; rcases h' with h' | h'; exact h1 h'; exact h2 h')
        · intro h
          refine ⟨fun hO => ?_, fun hQ => ?_⟩
          · have : cb (fun x => O x ∨ Q x) x = true := (cb_true _ _).mpr (Or.inl hO)
            rw [h] at this; exact absurd this (by simp)
          · have : cb (fun x => O x ∨ Q x) x = true := (cb_true _ _).mpr (Or.inr hQ)
            rw [h] at this; exact absurd this (by simp))
    have h4 := len_or (l := allIdx n) (h := cb fun x => O x ∨ Q x) (f := cb O) (g := cb Q)
      (fun x _ h => by rw [cb_true] at h; rw [cb_true, cb_true]; exact h)
    have hlen : (allIdx n).length = n*n := by simp [allIdx]
    omega

include hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 in
/-- **Checkmate with frozen zones never takes a win the defender could secure.** The count gives
    Black at least the points of O and his stones in the frozen zones, White at most the rest less
    the black stones and q-stones of the frozen zones; if White wins the count, White's area is larger
    at the end of any run of Black alone. -/
theorem mate_safe_frz (hS : ∃ s, Sw A D s = true) {aC dC : Nat}
    (hd : card n O + card n (fun x => Q x ∧ kindAt D x = some .b) ≤ dC)
    (ha : aC + card n O + card n Q ≤ n*n + card n (fun x => Q x ∧ kindAt D x = some .w))
    (hm : dC < aC) :
    area (endApp D t ms) .b < area (endApp D t ms) .w := by
  have h := score_frz hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hS
  omega

end

end SgoFrozen
