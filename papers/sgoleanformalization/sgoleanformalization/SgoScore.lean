/- SgoScore.lean — the score: checkmate never takes a win the defender could secure.

   The last step of rule 6.4a of the app, from stones to areas.

   D: the position of the count. White is the attacker, A an alive set
   of his, S its white stones (`Sw A D`). S cuts the rest of the board
   into zones. O: the points of the zones the count gives Black whole.
   Assumed of O: it is a union of zones; it holds every zone that is open
   (`Open`) or not clean (a q-stone, or a chain without a liberty).

   Black runs alone from D to P (the app's turns: `appBlackRun`). The game
   ends there. His stones that White alone could capture come off (6.4a);
   call the result E (`endD`). The areas are those of 6.2 (`area`).

   `score_app`: Black's area on E is at most |O|; White's is at least
   n*n − |O|. The count gives Black at least |O| and White at most
   n*n − |O|. So when the count says White wins, White wins on E too
   (`mate_safe`).

   The proof. A black stone of E is safe on P. Its zone is in O: clean
   zones by `noRobZ_app`, the others by assumption. An empty region of E
   lies in one zone (it never meets S). So every point that counts for
   Black lies in O. A zone outside O is clean on P (`BInv.run_app`); on E
   it holds no black stone and no q-stone. Its empty regions touch a
   stone (the board is connected, `board_conn`), and that stone is white.

   Assumed: S is not empty. If the attacker has no alive stones, the one
   zone is the whole board. On the app's boards (5×5 and larger) it has
   more than twelve inner points, so the count calls it open.
-/
import SgoDeco

open SgoGo SgoDisplay SgoInv SgoSwap SgoLife SgoZone SgoZoneRun SgoSolo SgoSoloZ SgoSafeZ SgoMate SgoMateZ SgoDeco

namespace SgoScore

variable {n : Nat}

/-! ### Regions -/

theorem reg_trans {A : Nat → Bool} {p q r : Nat} (h1 : Reg n A p q) (h2 : Reg n A q r) :
    Reg n A p r := by
  induction h2 with
  | refl _ _ => exact h1
  | step _ hb hA hadj ih => exact Reg.step ih hb hA hadj

theorem reg_symm {A : Nat → Bool} {p q : Nat} (h : Reg n A p q) : Reg n A q p := by
  induction h with
  | refl hb hA => exact Reg.refl hb hA
  | @step x q hx hb hA hadj ih =>
    exact reg_trans (Reg.step (Reg.refl hb hA) hx.board (reg_notS hx) (adjI_symm hadj)) ih

theorem reg_start {A : Nat → Bool} {p q : Nat} (h : Reg n A p q) : Reg n A p p := by
  induction h with
  | refl hb hA => exact Reg.refl hb hA
  | step _ _ _ _ ih => exact ih

theorem reg_mono {A B : Nat → Bool} (hAB : ∀ i, A i = false → B i = false) {p q : Nat}
    (h : Reg n A p q) : Reg n B p q := by
  induction h with
  | refl hb hA => exact Reg.refl hb (hAB _ hA)
  | step _ hb hA hadj ih => exact Reg.step ih hb (hAB _ hA) hadj

/-! ### The board is connected -/

theorem line_all {m c0 : Nat} {P : Nat → Prop} (h0 : c0 < m) (hP0 : P c0)
    (hup : ∀ c, c + 1 < m → P c → P (c+1)) (hdn : ∀ c, c + 1 < m → P (c+1) → P c) :
    ∀ c, c < m → P c := by
  have up : ∀ k, c0 + k < m → P (c0 + k) := by
    intro k
    induction k with
    | zero => intro _; exact hP0
    | succ k ih => intro hk; exact hup (c0 + k) (by omega) (ih (by omega))
  have dn : ∀ k, k ≤ c0 → P (c0 - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hP0
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have e : c0 - k = (c0 - (k+1)) + 1 := by omega
      rw [e] at h1
      exact hdn _ (by omega) h1
  intro c hc
  by_cases h : c0 ≤ c
  · have h1 := up (c - c0) (by omega)
    rwa [show c0 + (c - c0) = c by omega] at h1
  · have h1 := dn (c0 - c) (by omega)
    rwa [show c0 - (c0 - c) = c by omega] at h1

theorem divmod {r c : Nat} (hc : c < n) : (r*n + c) / n = r ∧ (r*n + c) % n = c := by
  have hn : 0 < n := by omega
  constructor
  · rw [show r*n + c = c + r*n by omega, Nat.add_mul_div_right c r hn, Nat.div_eq_of_lt hc]
    omega
  · rw [show r*n + c = c + r*n by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem adj_right {r c : Nat} (hc : c + 1 < n) : adjI n (r*n + c + 1) (r*n + c) = true := by
  have h1 := divmod (n := n) (r := r) (c := c) (by omega)
  have h2 := divmod (n := n) (r := r) (c := c + 1) hc
  rw [← Nat.add_assoc] at h2
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  simp only [adjI, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega

theorem adj_down {r c : Nat} (hc : c < n) : adjI n ((r+1)*n + c) (r*n + c) = true := by
  have h1 := divmod (n := n) (r := r) hc
  have h2 := divmod (n := n) (r := r + 1) hc
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  simp only [adjI, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega

theorem at_board {r c : Nat} (hr : r < n) (hc : c < n) : r*n + c ∈ allIdx n := by
  have h1 : (r+1)*n ≤ n*n := Nat.mul_le_mul_right n hr
  have h2 : (r+1)*n = r*n + n := Nat.succ_mul r n
  exact mem_allIdx.mpr (by omega)

/-- A set of board points that holds x and every neighbor of its points holds the whole board. -/
theorem board_conn {E : Nat → Prop} {x : Nat} (hx : x ∈ allIdx n) (hEx : E x)
    (hcl : ∀ y z, E y → z ∈ allIdx n → adjI n z y = true → E z) :
    ∀ s, s ∈ allIdx n → E s := by
  have hxn : x < n*n := mem_allIdx.mp hx
  have hn : 0 < n := by
    cases n with
    | zero => simp at hxn
    | succ k => omega
  have hdm : ∀ q, q < n*n → q / n < n ∧ q % n < n ∧ q = (q / n) * n + q % n := by
    intro q hq
    refine ⟨(Nat.div_lt_iff_lt_mul hn).mpr hq, Nat.mod_lt q hn, ?_⟩
    have := Nat.div_add_mod q n
    rw [Nat.mul_comm] at this
    exact this.symm
  obtain ⟨hxr, hxc, hxe⟩ := hdm x hxn
  have hrow : ∀ c, c < n → E ((x / n) * n + c) := by
    refine line_all (P := fun c => E ((x / n) * n + c)) hxc ?_ ?_ ?_
    · show E ((x / n) * n + x % n)
      rw [← hxe]
      exact hEx
    · intro c hc h
      show E ((x / n) * n + (c + 1))
      rw [← Nat.add_assoc]
      exact hcl _ _ h (by rw [Nat.add_assoc]; exact at_board hxr hc) (adj_right hc)
    · intro c hc h
      have h' : E ((x / n) * n + c + 1) := by rw [Nat.add_assoc]; exact h
      exact hcl _ _ h' (at_board hxr (by omega)) (adjI_symm (adj_right hc))
  have hall : ∀ r, r < n → ∀ c, c < n → E (r * n + c) := by
    refine line_all (P := fun r => ∀ c, c < n → E (r * n + c)) hxr hrow ?_ ?_
    · intro r hr h c hc
      exact hcl _ _ (h c hc) (at_board hr hc) (adj_down hc)
    · intro r hr h c hc
      exact hcl _ _ (h c hc) (at_board (by omega) hc) (adjI_symm (adj_down hc))
  intro s hs
  obtain ⟨hsr, hsc, hse⟩ := hdm s (mem_allIdx.mp hs)
  rw [hse]
  exact hall _ hsr _ hsc

/-! ### Areas (rule 6.2) and the end of the game (6.4a) -/

/-- The empty region of x counts for c: it is next to a stone of color c, and to no stone of the
    other color (q-stones count for neither). -/
def ForC (X : Display n) (c : DKind) (x : Nat) : Prop :=
  (∃ y z, Reg n (occD X) x y ∧ adjI n z y = true ∧ kindAt X z = some c) ∧
  ¬ ∃ y z, Reg n (occD X) x y ∧ adjI n z y = true ∧ kindAt X z = some c.opp

/-- x counts for c: a stone of color c, or an empty point whose region counts for c. -/
def Counts (X : Display n) (c : DKind) (x : Nat) : Prop :=
  kindAt X x = some c ∨ (kindAt X x = none ∧ ForC X c x)

open Classical in
/-- The area of c (6.2): its stones and the empty points of the regions that count for it. -/
noncomputable def area (X : Display n) (c : DKind) : Nat :=
  ((allIdx n).filter fun x => decide (Counts X c x)).length

open Classical in
/-- The number of board points in O. -/
noncomputable def card (n : Nat) (O : Nat → Prop) : Nat :=
  ((allIdx n).filter fun x => decide (O x)).length

/-- Black's stone p of P is safe: White alone, Black passing, never captures it. -/
def Safe (P : Display n) (t p : Nat) : Prop :=
  ∀ ms' : List (Option Nat), AppLegalRun P t ms' → kindAt (appWhiteRun P t ms') p = some .b

open Classical in
/-- The end of the game: the black stones not in K come off. -/
noncomputable def endD (P : Display n) (K : Nat → Prop) : Display n :=
  ⟨(Array.range (n*n)).map fun q => if kindAt P q = some .b ∧ ¬ K q then none else P.get q⟩

open Classical in
theorem kind_end (P : Display n) (hw : WFD P) (K : Nat → Prop) (q : Nat) :
    kindAt (endD P K) q = if kindAt P q = some .b ∧ ¬ K q then none else kindAt P q := by
  unfold endD
  rw [show kindAt (⟨(Array.range (n*n)).map fun q =>
      if kindAt P q = some .b ∧ ¬ K q then none else P.get q⟩ : Display n) q =
      ((⟨(Array.range (n*n)).map fun q =>
      if kindAt P q = some .b ∧ ¬ K q then none else P.get q⟩ : Display n).get q).map (·.1) from rfl,
    get_map_range]
  by_cases hq : q < n*n
  · rw [if_pos hq]
    by_cases hc : kindAt P q = some .b ∧ ¬ K q
    · rw [if_pos hc, if_pos hc]
      rfl
    · rw [if_neg hc, if_neg hc]
      rfl
  · rw [if_neg hq, SgoSolo.kind_oob hw hq]
    split <;> rfl

theorem end_wfd {P : Display n} (_ : WFD P) {K : Nat → Prop} : WFD (endD P K) := by
  unfold WFD endD
  simp

theorem occ_false {X : Display n} {x : Nat} : occD X x = false ↔ kindAt X x = none := by
  unfold occD kindAt
  cases X.get x <;> simp

/-- The black stones of the end are the safe black stones of P. -/
theorem end_b {P : Display n} (hw : WFD P) {K : Nat → Prop} {x : Nat}
    (h : kindAt (endD P K) x = some .b) : kindAt P x = some .b ∧ K x := by
  rw [kind_end P hw K x] at h
  by_cases hc : kindAt P x = some .b ∧ ¬ K x
  · rw [if_pos hc] at h
    exact absurd h (by simp)
  · rw [if_neg hc] at h
    exact ⟨h, Classical.byContradiction fun hK => hc ⟨h, hK⟩⟩

/-- Other points keep their kind. -/
theorem end_ne_b {P : Display n} (hw : WFD P) {K : Nat → Prop} {x : Nat} {k : DKind}
    (hk : k ≠ .b) : kindAt (endD P K) x = some k ↔ kindAt P x = some k := by
  rw [kind_end P hw K x]
  by_cases hc : kindAt P x = some .b ∧ ¬ K x
  · rw [if_pos hc, hc.1]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h
      have : DKind.b = k := Option.some.inj h
      exact absurd this.symm hk
  · rw [if_neg hc]

/-- The end after Black's run from D: his stones that White alone could capture come off. -/
noncomputable def endApp (D : Display n) (t : Nat) (ms : List (Option Nat)) : Display n :=
  endD (appBlackRun D t ms) (Safe (appBlackRun D t ms) (t + ms.length))

/-! ### Counting -/

open Classical in
theorem filter_compl (l : List Nat) (O : Nat → Prop) :
    (l.filter fun x => decide (O x)).length + (l.filter fun x => decide (¬ O x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : O a
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h])]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h])]
      simp only [List.length_cons]
      omega

/-! ### The theorem -/

section
variable {D : Display n} {A : Nat → Bool} {HA : Nat → Nat} {t : Nat} {ms : List (Option Nat)}

/-- Black's run keeps the setting of a clean zone (the first half of `noRobZ_app`). -/
theorem binv_app (hwD : WFD D) (hA : Alive (swapD D) A HA) (ht : 0 < t) (hst : StampsBelow D t)
    (hL : AppBLegal D t ms) {p : Nat} (hclean : CleanZ D (Reg n (Sw A D) p)) :
    BInv A HA (Sw A D) (Reg n (Sw A D) p) (appBlackRun D t ms) (t + ms.length) := by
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
  exact BInv.run_app hAZ hSA ms D t h0 hL

/-- The setting along Black's run with the empty zone (of a point off the board): A stays alive, its
    white stones stay white. -/
theorem binv_off (hwD : WFD D) (hA : Alive (swapD D) A HA) (ht : 0 < t) (hst : StampsBelow D t)
    (hL : AppBLegal D t ms) :
    BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) (appBlackRun D t ms) (t + ms.length) :=
  binv_app hwD hA ht hst hL (fun _ hx =>
    absurd (reg_start hx).board (fun h => Nat.lt_irrefl _ (mem_allIdx.mp h)))

variable (hwD : WFD D) (hA : Alive (swapD D) A HA) (ht : 0 < t) (hst : StampsBelow D t)
  (hL : AppBLegal D t ms) {O : Nat → Prop}
  (hO1 : ∀ p q, O p → Reg n (Sw A D) p q → O q)
  (hO2 : ∀ p, Reg n (Sw A D) p p → (Open D (Sw A D) p ∨ ¬ CleanZ D (Reg n (Sw A D) p)) → O p)

include hwD hA ht hst hL hO2 in
/-- A black stone of the end lies in O. -/
theorem black_O {x : Nat} (hx : kindAt (endApp D t ms) x = some .b) : O x := by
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
  by_cases hc : CleanZ D (Reg n (Sw A D) x)
  · exact hO2 x hx0 (Or.inl (noRobZ_app hwD hA t ht hst ms hL hc hb hsafe))
  · exact hO2 x hx0 (Or.inr hc)

include hwD hA ht hst hL in
/-- The white stones of A stay white at the end. -/
theorem sw_end {v : Nat} (hv : Sw A D v = true) : kindAt (endApp D t ms) v = some .w := by
  have hB := binv_off hwD hA ht hst hL
  exact (end_ne_b hB.wf (by decide)).mpr (hB.sw v hv)

include hwD hA ht hst hL in
/-- An empty point of the end lies in no stone of S. -/
theorem end_mono (i : Nat) (h : occD (endApp D t ms) i = false) : Sw A D i = false := by
  cases hS : Sw A D i with
  | false => rfl
  | true =>
    have h1 := sw_end hwD hA ht hst hL hS
    rw [occ_false.mp h] at h1
    exact absurd h1 (by simp)

include hwD hA ht hst hL hO1 hO2 in
/-- An empty region of the end next to a black stone lies in O. -/
theorem near_black_O {x : Nat}
    (h : ∃ y z, Reg n (occD (endApp D t ms)) x y ∧ adjI n z y = true ∧
      kindAt (endApp D t ms) z = some .b) : O x := by
  obtain ⟨y, z, hy, hadj, hz⟩ := h
  have hB := binv_off hwD hA ht hst hL
  have hOz := black_O hwD hA ht hst hL hO2 hz
  have hyS : Reg n (Sw A D) x y := reg_mono (end_mono hwD hA ht hst hL) hy
  have hzP := (end_b hB.wf hz).1
  have hzb : z ∈ allIdx n := by
    apply Classical.byContradiction
    intro hn
    rw [SgoSolo.kind_oob hB.wf (fun h' => hn (mem_allIdx.mpr h'))] at hzP
    exact absurd hzP (by simp)
  have hzS : Sw A D z = false := by
    cases hS : Sw A D z with
    | false => rfl
    | true => rw [sw_end hwD hA ht hst hL hS] at hz; exact absurd hz (by decide)
  exact hO1 z x hOz (reg_symm (Reg.step hyS hzb hzS hadj))

include hwD hA ht hst hL hO1 hO2 in
/-- Every point that counts for Black at the end lies in O. -/
theorem counts_b {x : Nat} (h : Counts (endApp D t ms) .b x) : O x := by
  rcases h with h | ⟨_, h1, _⟩
  · exact black_O hwD hA ht hst hL hO2 h
  · exact near_black_O hwD hA ht hst hL hO1 hO2 h1

include hwD hA ht hst hL hO1 hO2 in
/-- Every board point outside O counts for White at the end. -/
theorem counts_w (hS : ∃ s, Sw A D s = true) {x : Nat} (hxb : x ∈ allIdx n) (hnO : ¬ O x) :
    Counts (endApp D t ms) .w x := by
  have hB := binv_off hwD hA ht hst hL
  have hwP := hB.wf
  cases hSx : Sw A D x with
  | true => exact Or.inl (sw_end hwD hA ht hst hL hSx)
  | false =>
    have hx0 : Reg n (Sw A D) x x := Reg.refl hxb hSx
    have hcl : CleanZ D (Reg n (Sw A D) x) :=
      Classical.byContradiction fun hc => hnO (hO2 x hx0 (Or.inr hc))
    have hcP := (binv_app hwD hA ht hst hL hcl).clean
    have hnb : ∀ z, Reg n (Sw A D) x z → kindAt (endApp D t ms) z ≠ some .b := fun z hz hzb =>
      hnO (hO1 z x (black_O hwD hA ht hst hL hO2 hzb) (reg_symm hz))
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
      · -- a stone next to the region: the board is connected and S has a stone
        obtain ⟨s, hs⟩ := hS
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
      · -- no black stone next to the region
        intro h
        exact hnO (near_black_O hwD hA ht hst hL hO1 hO2 h)

open Classical in
include hwD hA ht hst hL hO1 hO2 in
/-- **The score.** Black runs alone from D (the app's turns), then his stones that White alone could
    capture come off. Black's area is then at most the number of points in O; White's at least the
    number of the others. -/
theorem score_app (hS : ∃ s, Sw A D s = true) :
    area (endApp D t ms) .b ≤ card n O ∧ n*n ≤ area (endApp D t ms) .w + card n O := by
  constructor
  · unfold area card
    exact filter_len_le (fun x _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact counts_b hwD hA ht hst hL hO1 hO2 hx)
  · have h1 := filter_compl (allIdx n) O
    have hlen : (allIdx n).length = n*n := by simp [allIdx]
    have h2 : ((allIdx n).filter fun x => decide (¬ O x)).length ≤ area (endApp D t ms) .w := by
      unfold area
      exact filter_len_le (fun x hx h => by
        simp only [decide_eq_true_eq] at h ⊢
        exact counts_w hwD hA ht hst hL hO1 hO2 hS hx h)
    unfold card
    omega

include hwD hA ht hst hL hO1 hO2 in
/-- **Checkmate never takes a win the defender could secure.** Let the count give Black at least the
    points of O and White at most the others (an open zone goes to Black whole), and say White wins
    the count. Then after any run of Black alone, at the end, White's area is larger. -/
theorem mate_safe (hS : ∃ s, Sw A D s = true) {aC dC : Nat}
    (hd : card n O ≤ dC) (ha : aC + card n O ≤ n*n) (hm : dC < aC) :
    area (endApp D t ms) .b < area (endApp D t ms) .w := by
  have h := score_app hwD hA ht hst hL hO1 hO2 hS
  omega

end

end SgoScore
