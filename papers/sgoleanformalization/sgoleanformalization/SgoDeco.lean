/- SgoDeco.lean — the app's decoherence, and the life and checkmate theorems for the app's turns.

   The app (not the paper) ends a turn with one more step, its rule 5.5:
   a q-group without liberties, next to stones of one color only, none
   of them in a chain without liberties, takes that color (`decohere`).
   The stamps stay; nothing is removed; no empty point is filled.

   Part A: the step. `kind_deco`: it changes only q-stones (`kind_deco_ne_r`);
   `deco_excl`: never to both colors; `deco_congr`: a whole q-group at
   once; `comp_deco`: chains of black or white stones only grow;
   `kind_deco_swap`: it commutes with the color swap.

   Part B: life survives it (`alive_deco`), so an alive set is safe
   under the app's runs (`alive_white_run_app`).

   Part C: the checkmate count never robs the defender under the app's
   turns (`noRobZ_app`): the clean-zone proof (SgoZoneRun, SgoSoloZ,
   SgoSafeZ, SgoMateZ) with the step added. A clean zone holds no
   q-stone, so the step changes nothing in it; it keeps the zone clean
   and the wall standing; on a display without q-stones it is nothing.
-/
import SgoMateZ

open SgoGo SgoDisplay SgoInv SgoSwap SgoLife SgoZone SgoZoneRun SgoSolo SgoSoloZ SgoSafeZ SgoMate SgoMateZ

namespace SgoDeco

variable {n : Nat}

/-! ### Part A: the step -/

/-- The q-group of x decoheres to c: x is a q-stone, its q-group has no liberty, a stone of color c
    is next to it, and every stone next to it that is not a q-stone has the color c and a chain with
    a liberty. -/
def Deco (D : Display n) (x : Nat) (c : DKind) : Prop :=
  kindAt D x = some .r ∧ noLibD D (componentD D x) = true ∧
  (∃ y z, y ∈ componentD D x ∧ z ∈ allIdx n ∧ adjI n z y = true ∧ kindAt D z = some c) ∧
  ∀ y z, y ∈ componentD D x → z ∈ allIdx n → adjI n z y = true → kindAt D z ≠ some .r →
    kindAt D z = some c ∧ noLibD D (componentD D z) = false

open Classical in
/-- The app's decoherence (its rule 5.5), at the end of a turn. -/
noncomputable def decohere (D : Display n) : Display n :=
  ⟨(Array.range (n*n)).map fun x =>
    if Deco D x .b then (D.get x).map (fun cs => (DKind.b, cs.2))
    else if Deco D x .w then (D.get x).map (fun cs => (DKind.w, cs.2)) else D.get x⟩

section
variable {D : Display n}

theorem deco_r {x : Nat} {c : DKind} (h : Deco D x c) : kindAt D x = some .r := h.1

theorem deco_wfd : WFD (decohere D) := by
  show ((Array.range (n*n)).map _).size = n*n
  simp

open Classical in
theorem get_deco (hw : WFD D) (x : Nat) :
    (decohere D).get x =
      if Deco D x .b then (D.get x).map (fun cs => (DKind.b, cs.2))
      else if Deco D x .w then (D.get x).map (fun cs => (DKind.w, cs.2)) else D.get x := by
  unfold decohere
  rw [get_map_range]
  by_cases hx : x < n*n
  · rw [if_pos hx]
  · rw [if_neg hx]
    have hg : D.get x = none := SgoLife.get_oob D hw x hx
    have hk : kindAt D x = none := SgoLife.kind_none_of_get hg
    have hb : ¬ Deco D x .b := fun h => by rw [deco_r h] at hk; exact absurd hk (by simp)
    have hw' : ¬ Deco D x .w := fun h => by rw [deco_r h] at hk; exact absurd hk (by simp)
    rw [if_neg hb, if_neg hw', hg]

open Classical in
theorem kind_deco (hw : WFD D) (x : Nat) :
    kindAt (decohere D) x =
      if Deco D x .b then some .b else if Deco D x .w then some .w else kindAt D x := by
  unfold kindAt
  rw [get_deco hw x]
  by_cases hb : Deco D x .b
  · rw [if_pos hb, if_pos hb]
    have hk := deco_r hb
    unfold kindAt at hk
    cases hg : D.get x with
    | none => rw [hg] at hk; exact absurd hk (by simp)
    | some cs => rfl
  · rw [if_neg hb, if_neg hb]
    by_cases hw' : Deco D x .w
    · rw [if_pos hw', if_pos hw']
      have hk := deco_r hw'
      unfold kindAt at hk
      cases hg : D.get x with
      | none => rw [hg] at hk; exact absurd hk (by simp)
      | some cs => rfl
    · rw [if_neg hw', if_neg hw']

theorem stamp_deco (hw : WFD D) (x : Nat) : stampAt (decohere D) x = stampAt D x := by
  unfold stampAt
  rw [get_deco hw x]
  split
  · cases D.get x <;> rfl
  · split
    · cases D.get x <;> rfl
    · rfl

theorem occ_deco (hw : WFD D) (x : Nat) : occD (decohere D) x = occD D x := by
  unfold occD
  rw [get_deco hw x]
  split
  · cases D.get x <;> rfl
  · split
    · cases D.get x <;> rfl
    · rfl

theorem stamps_deco (hw : WFD D) {t : Nat} (h : StampsBelow D t) : StampsBelow (decohere D) t :=
  fun x => by rw [stamp_deco hw x]; exact h x

/-- Only q-stones change. -/
theorem kind_deco_ne_r (hw : WFD D) {x : Nat} (h : kindAt D x ≠ some .r) :
    kindAt (decohere D) x = kindAt D x := by
  rw [kind_deco hw x]
  have hb : ¬ Deco D x .b := fun h' => h (deco_r h')
  have hw' : ¬ Deco D x .w := fun h' => h (deco_r h')
  rw [if_neg hb, if_neg hw']

/-- A q-stone after the step was one before, and its q-group did not decohere. -/
theorem kind_deco_r (hw : WFD D) {x : Nat} (h : kindAt (decohere D) x = some .r) :
    kindAt D x = some .r ∧ ¬ Deco D x .b ∧ ¬ Deco D x .w := by
  rw [kind_deco hw x] at h
  by_cases hb : Deco D x .b
  · rw [if_pos hb] at h; exact absurd h (by decide)
  · rw [if_neg hb] at h
    by_cases hw' : Deco D x .w
    · rw [if_pos hw'] at h; exact absurd h (by decide)
    · rw [if_neg hw'] at h; exact ⟨h, hb, hw'⟩

/-- Never to both colors. -/
theorem deco_excl {x : Nat} (hb : Deco D x .b) : ¬ Deco D x .w := by
  intro hw
  rcases hb.2.2.1 with ⟨y, z, hy, hzb, hadj, hz⟩
  have h := (hw.2.2.2 y z hy hzb hadj (by rw [hz]; decide)).1
  rw [hz] at h
  exact absurd h (by decide)

/-- A whole q-group at once. -/
theorem deco_congr {x j : Nat} (hxb : x ∈ allIdx n) (hx : kindAt D x = some .r)
    (hj : j ∈ componentD D x) (c : DKind) : Deco D j c ↔ Deco D x c := by
  have heq := componentD_eq_mem D x j .r hxb hx hj
  have hjk : kindAt D j = some .r := componentD_kind D x .r hx j hj
  have hnl : noLibD D (componentD D j) = noLibD D (componentD D x) := noLibD_congr _ _ _ heq
  unfold Deco
  rw [hnl]
  constructor
  · rintro ⟨_, h2, ⟨y, z, hy, hzb, hadj, hz⟩, h4⟩
    exact ⟨hx, h2, ⟨y, z, (heq y).mp hy, hzb, hadj, hz⟩, fun y z hy => h4 y z ((heq y).mpr hy)⟩
  · rintro ⟨_, h2, ⟨y, z, hy, hzb, hadj, hz⟩, h4⟩
    exact ⟨hjk, h2, ⟨y, z, (heq y).mpr hy, hzb, hadj, hz⟩, fun y z hy => h4 y z ((heq y).mp hy)⟩

/-- A q-group with a liberty does not decohere. -/
theorem no_deco_of_lib {x e y : Nat} (heb : e ∈ allIdx n)
    (he : kindAt D e = none) (hy : y ∈ componentD D x) (hadj : adjI n e y = true) (c : DKind) :
    ¬ Deco D x c := by
  intro h
  have h1 := (noLibD_eq_false_iff D _).mpr ⟨e, heb, occ_false_of_kind he, y, hy, hadj⟩
  rw [h.2.1] at h1
  exact absurd h1 (by simp)

/-- Chains of black or white stones only grow. -/
theorem comp_deco (hw : WFD D) {y : Nat} {k : DKind} (hk : kindAt D y = some k) (hkr : k ≠ .r) :
    ∀ m, m ∈ componentD D y → m ∈ componentD (decohere D) y :=
  componentD_transport_rel D _ k y hk (fun m hm => by
    have hmk := componentD_kind D y k hk m hm
    rw [kind_deco_ne_r hw (by rw [hmk]; intro h; exact hkr (Option.some.inj h))]
    exact hmk)

theorem kind_swap_some {X : Display n} {z : Nat} {c : DKind} :
    kindAt (swapD X) z = some c ↔ kindAt X z = some c.opp := by
  rw [kindAt_swapD]
  cases hk : kindAt X z with
  | none => simp
  | some k => cases k <;> cases c <;> simp [DKind.opp]

theorem deco_swap {X : Display n} {x : Nat} {c : DKind} : Deco (swapD X) x c ↔ Deco X x c.opp := by
  unfold Deco
  simp only [componentD_swapD, noLibD_swapD]
  have hr : ∀ z, kindAt (swapD X) z = some .r ↔ kindAt X z = some .r := fun z => by
    rw [kind_swap_some]; rfl
  constructor
  · rintro ⟨h1, h2, ⟨y, z, hy, hzb, hadj, hz⟩, h4⟩
    refine ⟨(hr x).mp h1, h2, ⟨y, z, hy, hzb, hadj, kind_swap_some.mp hz⟩, fun y z hy hzb hadj hz => ?_⟩
    have h := h4 y z hy hzb hadj (fun h' => hz ((hr z).mp h'))
    exact ⟨kind_swap_some.mp h.1, h.2⟩
  · rintro ⟨h1, h2, ⟨y, z, hy, hzb, hadj, hz⟩, h4⟩
    refine ⟨(hr x).mpr h1, h2, ⟨y, z, hy, hzb, hadj, kind_swap_some.mpr hz⟩, fun y z hy hzb hadj hz => ?_⟩
    have h := h4 y z hy hzb hadj (fun h' => hz ((hr z).mpr h'))
    exact ⟨kind_swap_some.mpr h.1, h.2⟩

/-- The step commutes with the color swap, stone by stone. -/
theorem kind_deco_swap (hw : WFD D) (x : Nat) :
    kindAt (decohere (swapD D)) x = kindAt (swapD (decohere D)) x := by
  rw [kind_deco (swapD_wfd hw) x, kindAt_swapD (decohere D) x, kind_deco hw x, kindAt_swapD D x]
  have e1 : Deco (swapD D) x .b ↔ Deco D x .w := deco_swap
  have e2 : Deco (swapD D) x .w ↔ Deco D x .b := deco_swap
  by_cases hb : Deco D x .b
  · have hnw : ¬ Deco D x .w := deco_excl hb
    rw [if_neg (fun h => hnw (e1.mp h)), if_pos (e2.mpr hb), if_pos hb]; rfl
  · by_cases hw' : Deco D x .w
    · rw [if_pos (e1.mpr hw'), if_neg hb, if_pos hw']; rfl
    · rw [if_neg (fun h => hw' (e1.mp h)), if_neg (fun h => hb (e2.mp h)), if_neg hb, if_neg hw']

end

/-! ### Part B: life survives the step -/

section
variable {D : Display n} {F : Nat → Bool} {H : Nat → Nat}

/-- A trapped q-stone of an alive set has a black stone of the set next to it: a q-stone of the set
    with holes of its own has an empty neighbor. -/
theorem alive_q_trapped (hA : Alive D F H) {i : Nat} (hi : F i = true) (hk : kindAt D i = some .r)
    (ht : noLibD D (componentD D i) = true) :
    ∃ j, j ∈ allIdx n ∧ F j = true ∧ kindAt D j = some .b ∧ adjI n j i = true := by
  rcases hA.pre.qholes i hi hk with h | ⟨a, _, ha, _, _, ⟨ea, hea⟩, _, hca, _⟩
  · exact h
  · exfalso
    rcases hA.room ea (by rw [hea]; exact ha) with ⟨e, he, hemp⟩
    have heb := hA.pre.holeB e (by rw [he, hea]; exact ha)
    have h1 := (noLibD_eq_false_iff D _).mpr
      ⟨e, heb, occ_false_of_kind hemp, i, componentD_mem_self D i .r hk, hca e (he.trans hea)⟩
    rw [ht] at h1
    exact absurd h1 (by simp)

/-- A q-stone of an alive set never decoheres to the other color. -/
theorem alive_no_deco_w (hA : Alive D F H) {i : Nat} (hi : F i = true) : ¬ Deco D i .w := by
  intro h
  rcases alive_q_trapped hA hi h.1 h.2.1 with ⟨j, hjb, _, hkj, hadj⟩
  have h2 := (h.2.2.2 i j (componentD_mem_self D i .r h.1) hjb hadj (by rw [hkj]; decide)).1
  rw [hkj] at h2
  exact absurd h2 (by decide)

/-- **Life survives the decoherence.** An alive set of Black stays alive with the same holes: its
    q-stones turn black or stay, its chains only grow, its holes hold no q-stone. -/
theorem alive_deco (hw : WFD D) (hA : Alive D F H) : Alive (decohere D) F H := by
  have ne_r : ∀ {z : Nat} {k : DKind}, kindAt D z = some k → k ≠ .r → kindAt D z ≠ some .r :=
    fun h hk h' => hk (Option.some.inj (h.symm.trans h'))
  refine ⟨⟨hA.pre.board, ?_, ?_, ?_, hA.pre.holeB, hA.pre.holeOut, hA.pre.holeNb, ?_, ?_⟩, ?_, ?_⟩
  · -- stone
    intro i hi
    rcases hA.pre.stone i hi with hb | hr
    · left; rw [kind_deco_ne_r hw (ne_r hb (by decide))]; exact hb
    · rw [kind_deco hw i]
      by_cases hdb : Deco D i .b
      · left; rw [if_pos hdb]
      · rw [if_neg hdb, if_neg (alive_no_deco_w hA hi)]; right; exact hr
  · -- qcl
    intro i j hi hk hjb hjk hadj
    exact hA.pre.qcl i j hi (kind_deco_r hw hk).1 hjb (kind_deco_r hw hjk).1 hadj
  · -- bcl
    intro i j hi hk hjb hjk hadj
    have hki := kind_deco_r hw hk
    by_cases hjr : kindAt D j = some .r
    · exfalso
      have hjc : j ∈ componentD D i :=
        componentD_maximal D i .r hki.1 j hjb hjr i (componentD_mem_self D i .r hki.1) hadj
      have hib := hA.pre.board i hi
      rw [kind_deco hw j] at hjk
      by_cases hdb : Deco D j .b
      · exact hki.2.1 ((deco_congr hib hki.1 hjc .b).mp hdb)
      · rw [if_neg hdb] at hjk
        by_cases hdw : Deco D j .w
        · rw [if_pos hdw] at hjk; exact absurd hjk (by decide)
        · rw [if_neg hdw, hjr] at hjk; exact absurd hjk (by decide)
    · rw [kind_deco_ne_r hw hjr] at hjk
      exact hA.pre.bcl i j hi hki.1 hjb hjk hadj
  · -- bholes
    intro i hi hk
    by_cases hir : kindAt D i = some .r
    · have hdb : Deco D i .b := by
        rw [kind_deco hw i] at hk
        by_cases hdb : Deco D i .b
        · exact hdb
        · rw [if_neg hdb] at hk
          by_cases hdw : Deco D i .w
          · rw [if_pos hdw] at hk; exact absurd hk (by decide)
          · rw [if_neg hdw, hir] at hk; exact absurd hk (by decide)
      rcases alive_q_trapped hA hi hir hdb.2.1 with ⟨j, hjb, hFj, hkj, hadj⟩
      rcases hA.pre.bholes j hFj hkj with ⟨a, b, ha, hb, hab, hea, heb, hca, hcb⟩
      have hjD : kindAt (decohere D) j = some .b := by rw [kind_deco_ne_r hw (ne_r hkj (by decide))]; exact hkj
      have hij : i ∈ componentD (decohere D) j :=
        componentD_maximal _ j .b hjD i (hA.pre.board i hi) hk j (componentD_mem_self _ j .b hjD)
          (adjI_symm hadj)
      have heq := componentD_eq_mem _ j i .b hjb hjD hij
      have hsub := comp_deco hw hkj (by decide)
      refine ⟨a, b, ha, hb, hab, hea, heb, fun e he => ?_, fun e he => ?_⟩
      · rcases hca e he with ⟨p, hp, hpa⟩; exact ⟨p, (heq p).mpr (hsub p hp), hpa⟩
      · rcases hcb e he with ⟨p, hp, hpa⟩; exact ⟨p, (heq p).mpr (hsub p hp), hpa⟩
    · have hkD : kindAt D i = some .b := by rw [← kind_deco_ne_r hw hir]; exact hk
      rcases hA.pre.bholes i hi hkD with ⟨a, b, ha, hb, hab, hea, heb, hca, hcb⟩
      have hsub := comp_deco hw hkD (by decide)
      refine ⟨a, b, ha, hb, hab, hea, heb, fun e he => ?_, fun e he => ?_⟩
      · rcases hca e he with ⟨p, hp, hpa⟩; exact ⟨p, hsub p hp, hpa⟩
      · rcases hcb e he with ⟨p, hp, hpa⟩; exact ⟨p, hsub p hp, hpa⟩
  · -- qholes
    intro i hi hk
    have hki := kind_deco_r hw hk
    rcases hA.pre.qholes i hi hki.1 with ⟨j, hjb, hFj, hkj, hadj⟩ | h
    · exact Or.inl ⟨j, hjb, hFj, by rw [kind_deco_ne_r hw (ne_r hkj (by decide))]; exact hkj, hadj⟩
    · exact Or.inr h
  · -- kinds
    intro e he
    rcases hA.kinds e he with h | h
    · left; rw [kind_deco_ne_r hw (by rw [h]; simp)]; exact h
    · right; rw [kind_deco_ne_r hw (ne_r h (by decide))]; exact h
  · -- room
    intro e he
    rcases hA.room e he with ⟨e', he', hemp⟩
    exact ⟨e', he', by rw [kind_deco_ne_r hw (by rw [hemp]; simp)]; exact hemp⟩

end

/-! ### The app's runs: White alone (Black passing), each turn ending with the step -/

/-- White's run under the app's rules. -/
noncomputable def appWhiteRun : Display n → Nat → List (Option Nat) → Display n
  | D, _, [] => D
  | D, t, m :: ms => appWhiteRun (decohere (resolveTurn D t none m)) (t+1) ms

/-- Every move of the run is a pass or is played on an intersection empty when it is played. -/
def AppLegalRun : Display n → Nat → List (Option Nat) → Prop
  | _, _, [] => True
  | D, t, m :: ms =>
    (∀ j, m = some j → j ∈ allIdx n ∧ kindAt D j = none) ∧
    AppLegalRun (decohere (resolveTurn D t none m)) (t+1) ms

/-- **Life, under the app's rules.** White alone never captures a black stone of an alive set, the
    decoherence included; the set stays alive with the same holes. -/
theorem alive_white_run_app {F : Nat → Bool} {H : Nat → Nat} (ms : List (Option Nat)) :
    ∀ (D : Display n) (t : Nat), WFD D → 0 < t → Alive D F H → AppLegalRun D t ms →
    Alive (appWhiteRun D t ms) F H ∧
    (∀ i, F i = true → kindAt D i = some .b → kindAt (appWhiteRun D t ms) i = some .b) := by
  induction ms with
  | nil => intro D t _ _ hA _; exact ⟨hA, fun _ _ h => h⟩
  | cons m ms ih =>
    intro D t hw ht hA hL
    have hL1 : LegalRun D t [m] := ⟨hL.1, trivial⟩
    have h1 := alive_white_run [m] D t hw ht hA hL1
    have hR : whiteRun D t [m] = resolveTurn D t none m := rfl
    rw [hR] at h1
    have hwR := resolveTurn_wfd D t none m hw
    have h2 := ih (decohere (resolveTurn D t none m)) (t+1) deco_wfd (by omega) (alive_deco hwR h1.1) hL.2
    refine ⟨h2.1, fun i hi hb => h2.2 i hi ?_⟩
    rw [kind_deco_ne_r hwR (by rw [h1.2 i hi hb]; decide)]
    exact h1.2 i hi hb

/-! ### Part C: the clean-zone proof with the step -/

section
variable {X Y : Display n} {Z : Nat → Prop}

/-- A clean zone holds no q-stone, so the step changes nothing in it, and it stays clean. -/
theorem clean_deco (hw : WFD X) (hc : CleanZ X Z) : CleanZ (decohere X) Z := by
  intro x hx
  have hxr := (hc x hx).1
  refine ⟨by rw [kind_deco_ne_r hw hxr]; exact hxr, fun ho => ?_⟩
  rw [occ_deco hw x] at ho
  cases hk : kindAt X x with
  | none => rw [occ_false_of_kind hk] at ho; exact absurd ho (by simp)
  | some k =>
    have hkr : k ≠ .r := fun h => hxr (by rw [hk, h])
    rcases (noLibD_eq_false_iff _ _).mp ((hc x hx).2 ho) with ⟨q, hqb, hqe, r, hr, hadj⟩
    exact (noLibD_eq_false_iff _ _).mpr
      ⟨q, hqb, by rw [occ_deco hw q]; exact hqe, r, comp_deco hw hk hkr r hr, hadj⟩

/-- The wall stays: its stones are white, their chains only grow, their liberty stays empty. -/
theorem wall_deco (hw : WFD X) (hW : Wall X Z) : Wall (decohere X) Z := by
  intro u v hu hvb hadj hv
  rcases hW u v hu hvb hadj hv with ⟨hvw, q, hq, hqb, hqe, r, hr, hqr⟩
  refine ⟨by rw [kind_deco_ne_r hw (by rw [hvw]; decide)]; exact hvw, q, hq, hqb,
    by rw [occ_deco hw q]; exact hqe, r, comp_deco hw hvw (by decide) r hr, hqr⟩

theorem ZInv.deco {t : Nat} (h : ZInv X Z t) : ZInv (decohere X) Z t :=
  ⟨deco_wfd, h.ht, stamps_deco h.wf h.st, clean_deco h.wf h.clean, wall_deco h.wf h.wall⟩

theorem agree_deco (hwX : WFD X) (hwY : WFD Y) (hag : AgreeZ X Y Z) (hcX : CleanZ X Z)
    (hcY : CleanZ Y Z) : AgreeZ (decohere X) (decohere Y) Z := fun x hx => by
  rw [kind_deco_ne_r hwX (hcX x hx).1, kind_deco_ne_r hwY (hcY x hx).1]
  exact hag x hx

end

/-- **White's runs in Z are local, under the app's rules.** As `SgoZoneRun.zrun_agree`, each turn
    ending with the step. -/
theorem zrun_agree_app {Z : Nat → Prop} (hZb : ∀ x, Z x → x ∈ allIdx n) :
    ∀ (is : List Nat) (X Y : Display n) (t t' : Nat), (∀ i, i ∈ is → Z i) →
    ZInv X Z t → ZInv Y Z t' → AgreeZ X Y Z → AppLegalRun Y t' (is.map some) →
    AppLegalRun X t (is.map some) ∧
    AgreeZ (appWhiteRun X t (is.map some)) (appWhiteRun Y t' (is.map some)) Z ∧
    ZInv (appWhiteRun X t (is.map some)) Z (t + is.length) := by
  intro is
  induction is with
  | nil => intro X Y t t' _ hX _ hag _; exact ⟨trivial, hag, hX⟩
  | cons i is ih =>
    intro X Y t t' hz hX hY hag hL
    have hi := hz i (List.mem_cons_self i is)
    have hL' : (∀ j, some i = some j → j ∈ allIdx n ∧ kindAt Y j = none) ∧
        AppLegalRun (decohere (resolveTurn Y t' none (some i))) (t'+1) (is.map some) := hL
    have heY := (hL'.1 i rfl).2
    have heX : kindAt X i = none := by rw [hag i hi]; exact heY
    have hX1 := hX.turn hZb hi heX
    have hY1 := hY.turn hZb hi heY
    have hag1 := agree_deco hX1.wf hY1.wf (turn_agree hX hY hag hZb hi heX) hX1.clean hY1.clean
    have h := ih _ _ (t+1) (t'+1) (fun j hj => hz j (List.mem_cons_of_mem i hj)) (ZInv.deco hX1) (ZInv.deco hY1)
      hag1 hL'.2
    refine ⟨⟨?_, h.1⟩, h.2.1, ?_⟩
    · intro j hj
      have hij : i = j := Option.some.inj hj
      rw [← hij]
      exact ⟨hZb i hi, heX⟩
    · have hlen : t + (i :: is).length = t + 1 + is.length := by simp; omega
      rw [hlen]
      exact h.2.2

/-- A classical run of White is a run under the app's rules: on a display without q-stones the
    step is nothing (as `SgoSolo.run_sgo`). -/
theorem run_sgo_app : ∀ (is : List Nat) (A Q D : Display n) (t : Nat), Pos A → WFD D →
    SameCells D A → StampsBelow D t → 1 ≤ t → (∀ i, i ∈ is → i < n*n) →
    soloRun A is = some Q →
    AppLegalRun D t (is.map some) ∧ SameCells (appWhiteRun D t (is.map some)) Q := by
  intro is
  induction is with
  | nil =>
    intro A Q D t _ _ hc _ _ _ hrun
    have hQ : A = Q := Option.some.inj hrun
    rw [← hQ]
    exact ⟨trivial, hc⟩
  | cons i is ih =>
    intro A Q D t hA hw hc hst ht hb hrun
    have hi := hb i (List.mem_cons_self i is)
    cases hm : goMoveN n A .w i with
    | none =>
      have h0 : soloRun A (i :: is) = none := by
        show (goMoveN n A .w i).bind _ = none
        rw [hm]
        rfl
      rw [h0] at hrun
      exact absurd hrun (by simp)
    | some B =>
      have hrunB : soloRun B is = some Q := by
        have h0 : soloRun A (i :: is) = soloRun B is := by
          show (goMoveN n A .w i).bind _ = _
          rw [hm]
          rfl
        rw [← h0]
        exact hrun
      have h1 := onestage_right t ht A D i hA.wfd hw hi hA.classical hA.legal hc hst B hm
      have hPB : Pos B := Step.pos ⟨i, hi, hm⟩ hA
      have hwR := resolveTurn_wfd D t none (some i) hw
      have h1' : SameCells (decohere (resolveTurn D t none (some i))) B := fun z => by
        rw [kind_deco_ne_r hwR (by rw [h1 z]; exact hPB.classical z)]
        exact h1 z
      have h2 := ih B Q (decohere (resolveTurn D t none (some i))) (t+1) hPB deco_wfd h1'
        (stamps_deco hwR (resolveTurn_stampsBelow D t none (some i) hst))
        (Nat.succ_le_succ (Nat.zero_le t)) (fun j hj => hb j (List.mem_cons_of_mem i hj)) hrunB
      refine ⟨⟨?_, h2.1⟩, h2.2⟩
      intro j hj
      have hij : i = j := Option.some.inj hj
      rw [← hij]
      exact ⟨SgoLife.mem_allIdx.mpr hi, by rw [hc i]; exact move_empty hm⟩

/-- **Safe is alive in a sealed clean zone, under the app's rules** (as `SgoSafeZ.zsafe_alive`). -/
theorem zsafe_alive_app {D : Display n} {Z : Nat → Prop} (hZb : ∀ x, Z x → x ∈ allIdx n)
    {t : Nat} (hD : ZInv D Z t) {p : Nat} (hpZ : Z p)
    (hsafe : ∀ is : List Nat, (∀ i, i ∈ is → Z i) → AppLegalRun D t (is.map some) →
      kindAt (appWhiteRun D t (is.map some)) p = some .b) :
    ∃ F H, Alive D F H ∧ F p = true ∧ (∀ e, H e ≠ 0 → Z e) := by
  have hZP := clean_zpos hZb hD
  have hQI := clean_zinv hZb hD
  have hag := clean_agree (Z := Z) hD.wf
  rcases zsafe_or_captured hZP p with ⟨F, H, hal, hp, hH⟩ | ⟨Q', hr, hQ'⟩
  · have hF : ∀ i, F i = true → Z i := by
      intro i hi
      apply Classical.byContradiction
      intro hz
      rcases hal.pre.stone i hi with h | h
      · exact hZP.nob i hz h
      · exact hZP.pos.classical i h
    exact ⟨F, H, alive_transfer hD hZP.pos.classical hal hF hH, hp, hH⟩
  · exfalso
    rcases hr.run with ⟨is, hb, hrun⟩
    have h1 := run_sgo_app is (cleanD D Z) Q' (cleanD D Z) t hZP.pos clean_wfd (fun _ => rfl)
      hQI.st hD.ht (fun i hi => (hb i hi).2) hrun
    have h2 := zrun_agree_app hZb is D (cleanD D Z) t t (fun i hi => (hb i hi).1) hD hQI
      hag.symm h1.1
    have h3 := hsafe is (fun i hi => (hb i hi).1) h2.1
    rw [h2.2.1 p hpZ, h1.2 p] at h3
    exact hQ' h3

/-! ### Black's run under the app's rules, and the theorem -/

/-- Black's run alone (White passing), each turn ending with the step. -/
noncomputable def appBlackRun : Display n → Nat → List (Option Nat) → Display n
  | D, _, [] => D
  | D, t, m :: ms => appBlackRun (decohere (resolveTurn D t m none)) (t+1) ms

def AppBLegal : Display n → Nat → List (Option Nat) → Prop
  | _, _, [] => True
  | D, t, m :: ms =>
    (∀ j, m = some j → j ∈ allIdx n ∧ kindAt D j = none) ∧
    AppBLegal (decohere (resolveTurn D t m none)) (t+1) ms

section
variable {A : Nat → Bool} {HA : Nat → Nat} {S : Nat → Bool} {p : Nat}

/-- The setting along Black's run survives the step. -/
theorem BInv.deco {Z : Nat → Prop} {X : Display n} {t : Nat} (h : BInv A HA S Z X t) :
    BInv A HA S Z (decohere X) t :=
  ⟨deco_wfd, h.ht, stamps_deco h.wf h.st,
    alive_congr (fun z => kind_deco_swap h.wf z) (alive_deco (swapD_wfd h.wf) h.alive),
    fun v hv => by rw [kind_deco_ne_r h.wf (by rw [h.sw v hv]; decide)]; exact h.sw v hv,
    clean_deco h.wf h.clean⟩

/-- **Black's run keeps the setting, under the app's rules.** -/
theorem BInv.run_app (hAZ : ∀ x, Reg n S p x → A x = false) (hSA : ∀ v, S v = true → A v = true) :
    ∀ (ms : List (Option Nat)) (X : Display n) (t : Nat), BInv A HA S (Reg n S p) X t →
    AppBLegal X t ms → BInv A HA S (Reg n S p) (appBlackRun X t ms) (t + ms.length) := by
  intro ms
  induction ms with
  | nil => intro X t h _; exact h
  | cons m ms ih =>
    intro X t h hL
    have hm : ∀ j, m = some j → j ∈ allIdx n ∧ kindAt (swapD X) j = none := fun j hj =>
      ⟨(hL.1 j hj).1, by rw [kindAt_swapD, (hL.1 j hj).2]; rfl⟩
    have h1 := BInv.deco (h.step hAZ hSA m hm)
    have h2 := ih _ (t+1) h1 hL.2
    have hlen : t + (m :: ms).length = t + 1 + ms.length := by simp; omega
    rw [hlen]
    exact h2

end

/-- **Checkmate never robs the defender, under the app's rules.** As `SgoMateZ.noRobZ`, every turn of
    both runs ending with the app's decoherence (rule 5.5). D: the position of the count; A an alive
    set of White there; the zone of p, cut by the white stones of A, clean on D. Black runs alone
    from D to P. If p is a black stone of P that White alone, Black passing, never captures, the
    zone of p is open on D. -/
theorem noRobZ_app {D : Display n} (hwD : WFD D) {A : Nat → Bool} {HA : Nat → Nat}
    (hA : Alive (swapD D) A HA) (t : Nat) (ht : 0 < t) (hst : StampsBelow D t)
    (ms : List (Option Nat)) (hL : AppBLegal D t ms) {p : Nat}
    (hclean : CleanZ D (Reg n (Sw A D) p))
    (hpb : kindAt (appBlackRun D t ms) p = some .b)
    (hsafe : ∀ ms' : List (Option Nat),
      AppLegalRun (appBlackRun D t ms) (t + ms.length) ms' →
      kindAt (appWhiteRun (appBlackRun D t ms) (t + ms.length) ms') p = some .b) :
    Open D (Sw A D) p := by
  have hSA : ∀ v, Sw A D v = true → A v = true := by
    intro v hv
    simp only [Sw, Bool.and_eq_true] at hv
    exact hv.1
  have hSw : ∀ v, Sw A D v = true → kindAt D v = some .w := by
    intro v hv
    simp only [Sw, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have hAZ : ∀ x, Reg n (Sw A D) p x → A x = false := by
    intro x hx
    cases hAx : A x with
    | false => rfl
    | true =>
      exfalso
      have hxS := reg_notS hx
      rcases hA.pre.stone x hAx with h | h
      · have hw := kind_swap_b.mp h
        have h1 : Sw A D x = true := by
          simp only [Sw, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hAx, hw⟩
        rw [hxS] at h1
        exact absurd h1 (by simp)
      · exact (hclean x hx).1 (kind_swap_r h)
  have h0 : BInv A HA (Sw A D) (Reg n (Sw A D) p) D t := ⟨hwD, ht, hst, hA, hSw, hclean⟩
  have hP := BInv.run_app hAZ hSA ms D t h0 hL
  have hpZ : Reg n (Sw A D) p p := by
    have hpb' : p ∈ allIdx n := by
      apply Classical.byContradiction
      intro hb
      rw [SgoSolo.kind_oob hP.wf (fun h => hb (mem_allIdx.mpr h))] at hpb
      exact absurd hpb (by simp)
    refine Reg.refl hpb' ?_
    cases hS : Sw A D p with
    | false => rfl
    | true => rw [hP.sw p hS] at hpb; exact absurd hpb (by decide)
  have hZI : ZInv (appBlackRun D t ms) (Reg n (Sw A D) p) (t + ms.length) :=
    ⟨hP.wf, by omega, hP.st, hP.clean, fun u v hu hvb hadj hv => by
      have hS := reg_out hu hvb hadj hv
      exact ⟨hP.sw v hS, (wall_libs hP.alive hAZ (hSA v hS) (hP.sw v hS)).2⟩⟩
  rcases zsafe_alive_app (fun x hx => hx.board) hZI hpZ (fun is _ hL' => hsafe _ hL') with
    ⟨F, H, hF, hp, _⟩
  exact noRobQ hwD hP.alive (fun i hi => ⟨hSA i hi, hP.sw i hi⟩) hF hp

end SgoDeco
