/- SgoMateZ.lean — checkmate never robs the defender: the clean-zone case.

   The last step of the proof of the checkmate count (PLAN_MATEZ.md,
   step 6). SgoMateQ proves: a point of an alive set of the defender,
   after any run of his alone, lies in an open zone. What it leaves out:
   a stone that is safe (the attacker alone never captures it) but in no
   alive set. With q-stones, or chains standing without liberties, such
   stones exist; the count gives every zone holding one to the defender.
   Here: in every other zone, safe is alive, so safe stones lie in open
   zones.

   The setting (as in SgoMateQ). White is the attacker, Black the
   defender. D is the position of the count; A is an alive set of White
   on D; S (`Sw`) its white stones on D; the zone of p is Reg n S p.
   The zone is *clean* on D: no q-stone in it, every chain meeting it has
   a liberty. Black runs alone from D to P.

   `noRobZ`: a black stone p of P that White alone, Black passing, never
   captures from P lies in an open zone of D.

   The proof. (1) A stone of A is never in the zone: a white one is in S,
   a q-stone would make the zone unclean. So the holes of A are constant
   on the zone (`hole_const`), and a chain of A, next to points of two
   different holes, has an empty neighbor outside the zone
   (`wall_libs`). (2) Black's run keeps A alive, S white, the zone clean
   (`BInv.run`, with SgoZoneTurn: a move outside the zone, a move inside,
   a pass). (3) So at P the zone is clean and sealed by its wall
   (`SgoZoneRun.ZInv`), and p, safe, lies in an alive set
   (`SgoSafeZ.zsafe_alive`). (4) `SgoMate.noRobQ_run` (SgoMateQ) concludes.
-/
import SgoMateQ
import SgoSafeZ

open SgoGo SgoDisplay SgoInv SgoSwap SgoLife SgoZone SgoZoneRun SgoMate SgoSafeZ

namespace SgoMateZ

variable {n : Nat}

/-- The white stones of A on D: they cut the board into the zones of the count. -/
def Sw (A : Nat → Bool) (D : Display n) : Nat → Bool :=
  fun i => A i && decide (kindAt D i = some .w)

theorem reg_notS {S : Nat → Bool} {p q : Nat} (h : Reg n S p q) : S q = false := by
  cases h with
  | refl _ h => exact h
  | step _ _ h _ => exact h

/-- A neighbor of a zone outside it is a stone of S. -/
theorem reg_out {S : Nat → Bool} {p u v : Nat} (hu : Reg n S p u) (hvb : v ∈ allIdx n)
    (hadj : adjI n v u = true) (hv : ¬ Reg n S p v) : S v = true := by
  cases hS : S v
  · exact absurd (Reg.step hu hvb hS hadj) hv
  · rfl

theorem kind_swap_r {D : Display n} {i : Nat} (h : kindAt (swapD D) i = some .r) :
    kindAt D i = some .r := by
  rw [kindAt_swapD] at h
  cases hk : kindAt D i with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some k =>
    rw [hk] at h
    cases k with
    | b => exact absurd h (by decide)
    | w => exact absurd h (by decide)
    | r => rfl

theorem kind_swap_none {D : Display n} {i : Nat} (h : kindAt (swapD D) i = none) :
    kindAt D i = none := by
  rw [kindAt_swapD] at h
  cases hk : kindAt D i with
  | none => rfl
  | some k => rw [hk] at h; exact absurd h (by simp)

/-- The holes of an alive set are constant on a region free of it. -/
theorem hole_const {X : Display n} {A : Nat → Bool} {HA : Nat → Nat} (hA : Alive X A HA)
    {S : Nat → Bool} {p : Nat} (hAZ : ∀ x, Reg n S p x → A x = false) {x : Nat}
    (hx : Reg n S p x) : HA x = HA p := by
  induction hx with
  | refl => rfl
  | @step x' q hr hqb hqS hadj ih =>
    have hq : Reg n S p q := Reg.step hr hqb hqS hadj
    by_cases h0 : HA x' = 0
    · by_cases hq0 : HA q = 0
      · rw [hq0, ← ih, h0]
      · rcases hA.pre.holeNb q x' hq0 (Reg.board hr) (adjI_symm hadj) with h | h
        · rw [hAZ x' hr] at h; exact absurd h (by simp)
        · rw [← ih, h]
    · rcases hA.pre.holeNb x' q h0 hqb hadj with h | h
      · rw [hAZ q hq] at h; exact absurd h (by simp)
      · rw [h, ih]

/-- A white stone of White's alive set: its chain has two different empty neighbors, and one
    outside the zone. -/
theorem wall_libs {X : Display n} {A : Nat → Bool} {HA : Nat → Nat} (hA : Alive (swapD X) A HA)
    {S : Nat → Bool} {p : Nat} (hAZ : ∀ x, Reg n S p x → A x = false) {v : Nat}
    (hv : A v = true) (hvw : kindAt X v = some .w) :
    (∃ q1 q2, q1 ≠ q2 ∧ q1 ∈ allIdx n ∧ q2 ∈ allIdx n ∧ occD X q1 = false ∧
      occD X q2 = false ∧ (∃ r, r ∈ componentD X v ∧ adjI n q1 r = true) ∧
      (∃ r, r ∈ componentD X v ∧ adjI n q2 r = true)) ∧
    (∃ q, ¬ Reg n S p q ∧ q ∈ allIdx n ∧ occD X q = false ∧
      ∃ r, r ∈ componentD X v ∧ adjI n q r = true) := by
  have hk : kindAt (swapD X) v = some .b := kind_swap_b.mpr hvw
  rcases hA.pre.bholes v hv hk with ⟨a, b, ha, hb, hab, ⟨ea, hea⟩, ⟨eb, heb⟩, hca, hcb⟩
  rcases hA.room ea (by rw [hea]; exact ha) with ⟨qa, hqa, hqak⟩
  rcases hA.room eb (by rw [heb]; exact hb) with ⟨qb, hqb, hqbk⟩
  rw [hea] at hqa
  rw [heb] at hqb
  have hqab : qa ≠ qb := fun h => hab (by rw [← hqa, ← hqb, h])
  have hba := hA.pre.holeB qa (by rw [hqa]; exact ha)
  have hbb := hA.pre.holeB qb (by rw [hqb]; exact hb)
  have hoa : occD X qa = false := by rw [← occD_swapD]; exact occ_false_of_kind hqak
  have hob : occD X qb = false := by rw [← occD_swapD]; exact occ_false_of_kind hqbk
  have hcA : ∃ r, r ∈ componentD X v ∧ adjI n qa r = true := by
    rcases hca qa hqa with ⟨r, hr, hadj⟩
    exact ⟨r, by rw [← componentD_swapD]; exact hr, hadj⟩
  have hcB : ∃ r, r ∈ componentD X v ∧ adjI n qb r = true := by
    rcases hcb qb hqb with ⟨r, hr, hadj⟩
    exact ⟨r, by rw [← componentD_swapD]; exact hr, hadj⟩
  refine ⟨⟨qa, qb, hqab, hba, hbb, hoa, hob, hcA, hcB⟩, ?_⟩
  by_cases hap : a = HA p
  · refine ⟨qb, fun h => ?_, hbb, hob, hcB⟩
    have h1 := hole_const hA hAZ h
    rw [hqb, ← hap] at h1
    exact hab h1.symm
  · refine ⟨qa, fun h => ?_, hba, hoa, hcA⟩
    have h1 := hole_const hA hAZ h
    rw [hqa] at h1
    exact hap h1

/-! ### Black's run keeps the zone clean -/

/-- The setting along Black's run: A alive for White, S white, the zone clean. -/
structure BInv (A : Nat → Bool) (HA : Nat → Nat) (S : Nat → Bool) (Z : Nat → Prop)
    (X : Display n) (t : Nat) : Prop where
  wf : WFD X
  ht : 0 < t
  st : StampsBelow X t
  alive : Alive (swapD X) A HA
  sw : ∀ v, S v = true → kindAt X v = some .w
  clean : CleanZ X Z

section
variable {A : Nat → Bool} {HA : Nat → Nat} {S : Nat → Bool} {p : Nat}

/-- One move of Black (or a pass), Black alone. -/
theorem BInv.step (hAZ : ∀ x, Reg n S p x → A x = false) (hSA : ∀ v, S v = true → A v = true)
    {X : Display n} {t : Nat} (h : BInv A HA S (Reg n S p) X t) (m : Option Nat)
    (hm : ∀ j, m = some j → j ∈ allIdx n ∧ kindAt (swapD X) j = none) :
    BInv A HA S (Reg n S p) (resolveTurn X t m none) (t+1) := by
  have hZb : ∀ x, Reg n S p x → x ∈ allIdx n := fun x hx => hx.board
  have hseal : Seal X (Reg n S p) := fun u v hu hvb hadj hv =>
    h.sw v (reg_out hu hvb hadj hv)
  have hrun := alive_white_run [m] (swapD X) t (swapD_wfd h.wf) h.ht h.alive ⟨hm, trivial⟩
  have heq : whiteRun (swapD X) t [m] = swapD (resolveTurn X t m none) := by
    show resolveTurn (swapD X) t none m = _
    exact resolveTurn_swapD X t m none
  rw [heq] at hrun
  refine ⟨resolveTurn_wfd X t m none h.wf, by omega, resolveTurn_stampsBelow X t m none h.st,
    hrun.1, ?_, ?_⟩
  · intro v hv
    exact kind_swap_b.mp (hrun.2 v (hSA v hv) (kind_swap_b.mpr (h.sw v hv)))
  · cases m with
    | none => exact (resolve_pass hZb h.clean t).2
    | some j =>
      have hj := hm j rfl
      have hje : kindAt X j = none := kind_swap_none hj.2
      by_cases hjZ : Reg n S p j
      · -- a move inside the zone
        have hmv : ZoneMove X (Reg n S p) t .b j :=
          { wf := h.wf, ht := h.ht, st := h.st, zb := hZb, clean := h.clean,
            wall := fun u v hu hvb hadj hv => by
              have hS := reg_out hu hvb hadj hv
              exact ⟨Or.inr (h.sw v hS),
                (wall_libs h.alive hAZ (hSA v hS) (h.sw v hS)).2⟩,
            cr := by decide, iz := hjZ, ie := hje }
        exact hmv.resolve_b.2
      · -- a move outside the zone: every chain meeting the zone keeps a liberty
        refine (resolve_outside_b hZb h.clean t hjZ hje ?_).2
        intro x hx hocc
        cases hk : kindAt X x with
        | none => rw [occ_false_of_kind hk] at hocc; exact absurd hocc (by simp)
        | some k =>
          by_cases hex : Exits X (Reg n S p) x
          · rcases first_exit hseal hx hk hex with ⟨u, v, hu, hv, hvb, hadj, _, hvc⟩
            have hS := reg_out hu hvb hadj hv
            rcases (wall_libs h.alive hAZ (hSA v hS) (h.sw v hS)).1 with
              ⟨q1, q2, h12, hb1, hb2, ho1, ho2, ⟨r1, hr1, ha1⟩, ⟨r2, hr2, ha2⟩⟩
            have heqc := componentD_eq_mem X x v k (hZb x hx) hk hvc
            by_cases h1 : q1 = j
            · exact ⟨q2, fun h2 => h12 (h1.trans h2.symm), hb2, ho2, r2, (heqc r2).mp hr2, ha2⟩
            · exact ⟨q1, h1, hb1, ho1, r1, (heqc r1).mp hr1, ha1⟩
          · rcases (noLibD_eq_false_iff _ _).mp ((h.clean x hx).2 hocc) with
              ⟨q, hqb, hqe, r, hr, hadj⟩
            have hrZ : Reg n S p r := comp_in hex hr
            have hqZ : Reg n S p q := by
              apply Classical.byContradiction
              intro hq
              rw [occD_of_kind (hseal r q hrZ hqb hadj hq)] at hqe
              exact absurd hqe (by simp)
            exact ⟨q, fun h => hjZ (h ▸ hqZ), hqb, hqe, r, hr, hadj⟩

/-- **Black's run keeps the setting.** -/
theorem BInv.run (hAZ : ∀ x, Reg n S p x → A x = false) (hSA : ∀ v, S v = true → A v = true) :
    ∀ (ms : List (Option Nat)) (X : Display n) (t : Nat), BInv A HA S (Reg n S p) X t →
    LegalRun (swapD X) t ms →
    BInv A HA S (Reg n S p) (swapD (whiteRun (swapD X) t ms)) (t + ms.length) := by
  intro ms
  induction ms with
  | nil =>
    intro X t h _
    show BInv A HA S (Reg n S p) (swapD (swapD X)) (t + 0)
    rw [swapD_swapD]
    exact h
  | cons m ms ih =>
    intro X t h hL
    have hL' : (∀ j, m = some j → j ∈ allIdx n ∧ kindAt (swapD X) j = none) ∧
        LegalRun (resolveTurn (swapD X) t none m) (t+1) ms := hL
    have h1 := h.step hAZ hSA m hL'.1
    have heq : resolveTurn (swapD X) t none m = swapD (resolveTurn X t m none) :=
      resolveTurn_swapD X t m none
    rw [heq] at hL'
    have h2 := ih (resolveTurn X t m none) (t+1) h1 hL'.2
    have hw : whiteRun (swapD X) t (m :: ms) =
        whiteRun (swapD (resolveTurn X t m none)) (t+1) ms := by
      show whiteRun (resolveTurn (swapD X) t none m) (t+1) ms = _
      rw [heq]
    have hlen : t + (m :: ms).length = t + 1 + ms.length := by simp; omega
    rw [hw, hlen]
    exact h2

end

/-! ### The theorem -/

/-- **Checkmate never robs the defender, in a clean zone.** D: the position of the count; A an
    alive set of White there; the zone of p (cut by the white stones of A) is clean on D. Black
    runs alone from D to P. If p is a black stone of P that White alone, Black passing, never
    captures, then the zone of p is open on D: the count gives it to Black. -/
theorem noRobZ {D : Display n} (hwD : WFD D) {A : Nat → Bool} {HA : Nat → Nat}
    (hA : Alive (swapD D) A HA) (t : Nat) (ht : 0 < t) (hst : StampsBelow D t)
    (ms : List (Option Nat)) (hL : LegalRun (swapD D) t ms) {p : Nat}
    (hclean : CleanZ D (Reg n (Sw A D) p))
    (hpb : kindAt (swapD (whiteRun (swapD D) t ms)) p = some .b)
    (hsafe : ∀ ms' : List (Option Nat),
      LegalRun (swapD (whiteRun (swapD D) t ms)) (t + ms.length) ms' →
      kindAt (whiteRun (swapD (whiteRun (swapD D) t ms)) (t + ms.length) ms') p = some .b) :
    Open D (Sw A D) p := by
  have hSA : ∀ v, Sw A D v = true → A v = true := by
    intro v hv
    simp only [Sw, Bool.and_eq_true] at hv
    exact hv.1
  have hSw : ∀ v, Sw A D v = true → kindAt D v = some .w := by
    intro v hv
    simp only [Sw, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  -- no stone of A lies in the zone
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
  have hP := BInv.run hAZ hSA ms D t h0 hL
  -- p lies in its zone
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
  -- at P the zone is clean and sealed by its wall
  have hZI : ZInv (swapD (whiteRun (swapD D) t ms)) (Reg n (Sw A D) p) (t + ms.length) :=
    ⟨hP.wf, by omega, hP.st, hP.clean, fun u v hu hvb hadj hv => by
      have hS := reg_out hu hvb hadj hv
      exact ⟨hP.sw v hS, (wall_libs hP.alive hAZ (hSA v hS) (hP.sw v hS)).2⟩⟩
  rcases zsafe_alive (fun x hx => hx.board) hZI hpZ (fun is _ hL' => hsafe _ hL') with
    ⟨F, H, hF, hp, _⟩
  exact noRobQ_run hwD hA t ht ms hL hF hp

end SgoMateZ
