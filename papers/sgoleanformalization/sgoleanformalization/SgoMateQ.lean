/- SgoMateQ.lean — checkmate never robs the defender, with q-stones.

   SgoMate proves `noRob` for positions without q-stones. Here the same
   holds on any position, q-stones included, on a board of any size.

   The setting. White is the attacker, Black the defender. A is an
   alive set of White (it may hold q-stones). The zones of the count
   are cut by S, the white stones of A: a q-stone of A lies in a zone.
   A zone is open (`Open`, SgoMate) when Black can fill it with black
   stones, q-stones included, but for some interior points left empty,
   so that the stone in question lies in an alive set.

   `noRobQ`: let P be the position after Black moved alone, A alive for
   White on P, S white there; let F be alive for Black on P (F may hold
   q-stones). Every point of F lies in an open zone of the position D of
   the count. `noRobQ_run`: the same along any run of Black alone from
   D, where S is the set of the white stones of A on D.

   What changes from SgoMate. (1) A point of F may be a q-stone. Its
   own holes (condition (3) of SgoLife) are good holes too: every point
   of such a hole is next to the q-stone. (2) The key lemma (`nestQ`):
   a white stone of A never lies in a good hole of F. For a hole next to
   a black component the proof of SgoMate's `nest` stands. For a hole
   next to a q-stone i: the white stone's component stays in the hole,
   so it is next to i; a hole of A next to that component has an empty
   point, which lies in the same hole of F, so it is next to i too; two
   neighbors of i are never neighbors of each other (the board is
   bipartite: `adjI_par`). (3) The filled display holds no q-stone in
   the zone, so the new alive set holds black stones only.

   Not here: a black stone that White alone never captures but that
   lies in no alive set (with q-stones the converse of life fails:
   standoffs). The count keeps such stones that are on the board
   already (6.4d), but this theorem does not cover the ones Black could
   make.
-/
import SgoMate

open SgoGo SgoDisplay SgoInv SgoSwap SgoLife

namespace SgoMate

variable {n : Nat}

/-! ### The board is bipartite -/

/-- Neighbors differ in the parity of row plus column. -/
theorem adjI_par {i j : Nat} (h : adjI n i j = true) :
    (i / n + i % n) % 2 ≠ (j / n + j % n) % 2 := by
  unfold adjI at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  generalize i / n = xi at h ⊢
  generalize i % n = yi at h ⊢
  generalize j / n = xj at h ⊢
  generalize j % n = yj at h ⊢
  omega

/-- Two neighbors of one point are not neighbors of each other. -/
theorem not_adj_common {i e c : Nat} (h1 : adjI n e i = true) (h2 : adjI n c i = true) :
    adjI n e c = false := by
  cases h : adjI n e c with
  | false => rfl
  | true =>
    have a := adjI_par h1
    have b := adjI_par h2
    have d := adjI_par h
    omega

section
variable {P : Display n} {A : Nat → Bool} {HA : Nat → Nat}
  {F : Nat → Bool} {H : Nat → Nat}

/-- A good hole of F: a hole every point of which is next to the
    component of a black stone of F, or next to a q-stone of F. -/
def GoodQ (P : Display n) (F : Nat → Bool) (H : Nat → Nat) (a : Nat) : Prop :=
  a ≠ 0 ∧ ∃ i, F i = true ∧
    ((kindAt P i = some .b ∧ ∀ e, H e = a → ∃ c, c ∈ componentD P i ∧ adjI n e c = true) ∨
     (kindAt P i = some .r ∧ ∀ e, H e = a → adjI n e i = true))

/-- **The key lemma.** A white stone of A never lies in a good hole of F. -/
theorem nestQ (hA : Alive (swapD P) A HA) (hF : Alive P F H)
    {a : Nat} (hg : GoodQ P F H a) {w : Nat} (hw : H w = a)
    (hwk : kindAt P w = some .w) : A w = false := by
  rcases hg with ⟨ha, i, hFi, hcase⟩
  cases hAw' : A w with
  | false => rfl
  | true =>
    exfalso
    have hwb : kindAt (swapD P) w = some .b := kind_swap_b.mpr hwk
    have hib' : i ∈ allIdx n := hF.pre.board i hFi
    rcases hA.pre.bholes w hAw' hwb with ⟨b1, b2, hb1, hb2, h12, ⟨e1, he1⟩, ⟨e2, he2⟩, c1, c2⟩
    -- an empty point of a hole of A lies in Black's hole a
    have empt : ∀ b, b ≠ 0 → (∃ e, HA e = b) →
        (∀ e, HA e = b → ∃ p, p ∈ componentD (swapD P) w ∧ adjI n e p = true) →
        ∃ e c, HA e = b ∧ kindAt P e = none ∧ H e = a ∧ H c = a ∧ adjI n e c = true := by
      intro b hb ⟨e0, he0⟩ cb
      rcases hA.room e0 (by rw [he0]; exact hb) with ⟨e, he, hemp⟩
      rw [he0] at he
      have hempP : kindAt P e = none := by
        rw [kindAt_swapD] at hemp
        cases h : kindAt P e with
        | none => rfl
        | some k => rw [h] at hemp; exact absurd hemp (by simp)
      rcases cb e he with ⟨c, hc, hadj⟩
      have hcP : c ∈ componentD P w := by
        rw [componentD_swapD] at hc
        exact hc
      have hcw : ConnK P .w w c := (componentD_mem_iff P w .w hwk c).mp hcP
      have hHc : H c = a := comp_in_hole hF ha hw c hcw
      have heb : e ∈ allIdx n := hA.pre.holeB e (by rw [he]; exact hb)
      have hHe : H e = a := by
        rcases hF.pre.holeNb c e (by rw [hHc]; exact ha) heb hadj with h | h
        · exact absurd hempP (F_occ hF h)
        · rw [h, hHc]
      exact ⟨e, c, he, hempP, hHe, hHc, hadj⟩
    rcases hcase with ⟨hib, hadjI⟩ | ⟨_, hadjq⟩
    · -- a hole next to a black component: Black's component lies in both holes of A
      have key : ∀ b, b ≠ 0 → (∃ e, HA e = b) →
          (∀ e, HA e = b → ∃ p, p ∈ componentD (swapD P) w ∧ adjI n e p = true) →
          ∀ m, m ∈ componentD P i → HA m = b := by
        intro b hb hex cb
        rcases empt b hb hex cb with ⟨e, _, he, _, hHe, _, _⟩
        rcases hadjI e hHe with ⟨d, hd, hdadj⟩
        have hdk : kindAt P d = some .b := componentD_kind P i .b hib d hd
        have hdb : d ∈ allIdx n := ConnK_board hib' ((componentD_mem_iff P i .b hib d).mp hd)
        have hHd : HA d = b := by
          rcases hA.pre.holeNb e d (by rw [he]; exact hb) hdb (adjI_symm hdadj) with h | h
          · rcases hA.pre.stone d h with h1 | h1 <;> rw [kindAt_swapD, hdk] at h1 <;>
              exact absurd h1 (by decide)
          · rw [h, he]
        intro m hm
        have hdm : ConnK P .b d m := ConnK_trans
          (ConnK_symm hib' hib ((componentD_mem_iff P i .b hib d).mp hd))
          ((componentD_mem_iff P i .b hib m).mp hm)
        exact comp_in_holeA hA hb hHd m hdm
      have k1 := key b1 hb1 ⟨e1, he1⟩ c1 i (componentD_mem_self P i .b hib)
      have k2 := key b2 hb2 ⟨e2, he2⟩ c2 i (componentD_mem_self P i .b hib)
      exact h12 (k1.symm.trans k2)
    · -- a hole next to a q-stone i: the empty point and the white stone are both next to i
      rcases empt b1 hb1 ⟨e1, he1⟩ c1 with ⟨e, c, _, _, hHe, hHc, hadj⟩
      have h1 := hadjq e hHe
      have h2 := hadjq c hHc
      rw [not_adj_common h1 h2] at hadj
      exact absurd hadj (by simp)

/-- The points of a good hole are not in S, when S holds white stones of A only. -/
theorem good_notS (hA : Alive (swapD P) A HA) (hF : Alive P F H)
    {S : Nat → Bool} (hS : ∀ i, S i = true → A i = true ∧ kindAt P i = some .w)
    {e : Nat} (hg : GoodQ P F H (H e)) : S e = false := by
  cases hSe : S e with
  | false => rfl
  | true =>
    have ⟨hAe, hek⟩ := hS e hSe
    rw [nestQ hA hF hg rfl hek] at hAe
    exact absurd hAe (by simp)

end

/-! ### The theorem -/

open Classical in
/-- **Checkmate never robs the defender, with q-stones.** D: the position
    of the count; P: the position after Black moved alone. A, alive for
    White on P (q-stones allowed); S, white stones of A (the zones are
    cut by S); F, alive for Black on P (q-stones allowed). A point p of
    F lies in an open zone of D. -/
theorem noRobQ {D P : Display n} (hwD : WFD D)
    {A : Nat → Bool} {HA : Nat → Nat} (hA : Alive (swapD P) A HA)
    {S : Nat → Bool} (hS : ∀ i, S i = true → A i = true ∧ kindAt P i = some .w)
    {F : Nat → Bool} {H : Nat → Nat} (hF : Alive P F H)
    {p : Nat} (hp : F p = true) : Open D S p := by
  -- the zone, the good holes in it, the fill
  let Rp : Nat → Prop := fun q => Reg n S p q
  let B : Nat → Bool := fun q => decide (Rp q)
  let Z : Nat → Bool := fun q => decide (Rp q ∧ GoodQ P F H (H q))
  let X := fillD D B Z
  have hB : ∀ q, B q = true ↔ Rp q := fun q => decide_eq_true_iff
  have hZ : ∀ q, Z q = true ↔ Rp q ∧ GoodQ P F H (H q) := fun q => decide_eq_true_iff
  have hBb : ∀ q, B q = true → q ∈ allIdx n := fun q h => ((hB q).mp h).board
  have hkX : ∀ q, kindAt X q =
      if Z q = true then none else if B q = true then some .b else kindAt D q :=
    kind_fill D hwD B Z hBb
  -- S holds white stones; F holds black stones and q-stones
  have hnotS : ∀ q, kindAt P q ≠ some .w → S q = false := by
    intro q hq
    cases h : S q with
    | false => rfl
    | true => exact absurd (hS q h).2 hq
  have hnotS_F : ∀ q, F q = true → S q = false := by
    intro q h
    apply hnotS
    rcases hF.pre.stone q h with h1 | h1 <;> rw [h1] <;> decide
  have hRp : Rp p := Reg.refl (hF.pre.board p hp) (hnotS_F p hp)
  -- a point of the zone in no hole: black in X
  have hXb : ∀ q, Rp q → H q = 0 → kindAt X q = some .b := by
    intro q hq h0
    rw [hkX q]
    have hz : ¬ Z q = true := fun h => ((hZ q).mp h).2.1 h0
    rw [if_neg hz, if_pos ((hB q).mpr hq)]
  -- the component of a black stone of F in the zone stays in the zone
  have hcompR : ∀ i, F i = true → kindAt P i = some .b → Rp i →
      ∀ m, m ∈ componentD P i → Rp m := by
    intro i _ hib hRi m hm
    have hconn := (componentD_mem_iff P i .b hib m).mp hm
    clear hm
    induction hconn with
    | refl => exact hRi
    | step _ hqi hqk hadj ih =>
      exact Reg.step ih hqi (hnotS _ (by rw [hqk]; decide)) hadj
  -- a good hole of a point of F in the zone lies in the zone
  have hgoodR : ∀ e c, Rp c → H e ≠ 0 → GoodQ P F H (H e) → adjI n e c = true → Rp e :=
    fun e c hRc he hg hadj =>
      Reg.step hRc (hF.pre.holeB e he) (good_notS hA hF hS hg) hadj
  -- the points of Z: a neighbor is in the zone, and in F or in the same hole
  have hZnb : ∀ e, Z e = true → ∀ q, q ∈ allIdx n → adjI n q e = true →
      Rp q ∧ (F q = true ∨ H q = H e) := by
    intro e he q hqb hadj
    have ⟨hRe, hg⟩ := (hZ e).mp he
    rcases hF.pre.holeNb e q hg.1 hqb hadj with h | h
    · exact ⟨Reg.step hRe hqb (hnotS_F q h) hadj, Or.inl h⟩
    · have hgq : GoodQ P F H (H q) := by rw [h]; exact hg
      exact ⟨Reg.step hRe hqb (good_notS hA hF hS hgq) hadj, Or.inr h⟩
  -- the new alive set and its holes
  let F' : Nat → Bool := fun q => decide (∃ i, F i = true ∧ Rp i ∧ q ∈ componentD X i)
  let H' : Nat → Nat := fun q => if Z q = true then H q else 0
  have hF' : ∀ q, F' q = true ↔ ∃ i, F i = true ∧ Rp i ∧ q ∈ componentD X i :=
    fun q => decide_eq_true_iff
  have hXi : ∀ i, F i = true → Rp i → kindAt X i = some .b := fun i hFi hRi =>
    hXb i hRi (hole_zero_of_F hF hFi)
  have hF'k : ∀ q, F' q = true → kindAt X q = some .b := by
    intro q hq
    rcases (hF' q).mp hq with ⟨i, hFi, hRi, hqc⟩
    exact componentD_kind X i .b (hXi i hFi hRi) q hqc
  have hH'z : ∀ e, H' e ≠ 0 → Z e = true := by
    intro e he
    by_cases hz : Z e = true
    · exact hz
    · exact absurd (by show (if Z e = true then H e else 0) = 0; rw [if_neg hz]) he
  have hH'eq : ∀ e, Z e = true → H' e = H e := fun e hz => by
    show (if Z e = true then H e else 0) = H e
    rw [if_pos hz]
  have hXz : ∀ e, Z e = true → kindAt X e = none := fun e hz => by rw [hkX e, if_pos hz]
  -- the members of a P-component of a black stone of F are black in X, so in its X-component
  have hgrow : ∀ i, F i = true → kindAt P i = some .b → Rp i →
      ∀ m, m ∈ componentD P i → m ∈ componentD X i := by
    intro i hFi hib hRi
    refine componentD_transport_rel P X .b i hib ?_
    intro m hm
    have hmk := componentD_kind P i .b hib m hm
    exact hXb m (hcompR i hFi hib hRi m hm) (hole_zero_of_black hF hmk)
  -- a good hole of a point of F in the zone: its points are in Z, labelled as in H
  have zof : ∀ a, GoodQ P F H a → (∀ e, H e = a → ∃ c, Rp c ∧ adjI n e c = true) →
      ∀ e, H e = a → Z e = true := by
    intro a hg hc e he
    rcases hc e he with ⟨c, hRc, hadj⟩
    exact (hZ e).mpr ⟨hgoodR e c hRc (by rw [he]; exact hg.1) (by rw [he]; exact hg) hadj,
      by rw [he]; exact hg⟩
  -- two holes in X next to the X-component of a point of F in the zone
  let Two : Nat → Prop := fun i => ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (∃ e, H' e = a) ∧ (∃ e, H' e = b) ∧
      (∀ e, H' e = a → ∃ c, c ∈ componentD X i ∧ adjI n e c = true) ∧
      (∀ e, H' e = b → ∃ c, c ∈ componentD X i ∧ adjI n e c = true)
  -- the transfer of a hole of H to H', given each of its points next to the X-component
  have xfer : ∀ i a, GoodQ P F H a → (∃ e, H e = a) →
      (∀ e, H e = a → ∃ c, Rp c ∧ c ∈ componentD X i ∧ adjI n e c = true) →
      (∃ e, H' e = a) ∧ (∀ e, H' e = a → ∃ c, c ∈ componentD X i ∧ adjI n e c = true) := by
    intro i a hg ⟨e0, he0⟩ hc
    have hz := zof a hg (fun e he => by
      rcases hc e he with ⟨c, hRc, _, hadj⟩
      exact ⟨c, hRc, hadj⟩)
    refine ⟨⟨e0, by rw [hH'eq e0 (hz e0 he0), he0]⟩, ?_⟩
    intro e he
    have hze := hH'z e (by rw [he]; exact hg.1)
    rw [hH'eq e hze] at he
    rcases hc e he with ⟨c, _, hcX, hadj⟩
    exact ⟨c, hcX, hadj⟩
  have twoB : ∀ i, F i = true → kindAt P i = some .b → Rp i → Two i := by
    intro i hFi hib hRi
    rcases hF.pre.bholes i hFi hib with ⟨a, b, ha, hb, hab, hea, heb, ca, cb⟩
    have gd : ∀ a', a' ≠ 0 → (∀ e, H e = a' → ∃ c, c ∈ componentD P i ∧ adjI n e c = true) →
        GoodQ P F H a' := fun a' ha' ca' => ⟨ha', i, hFi, Or.inl ⟨hib, ca'⟩⟩
    have cx : ∀ a', (∀ e, H e = a' → ∃ c, c ∈ componentD P i ∧ adjI n e c = true) →
        ∀ e, H e = a' → ∃ c, Rp c ∧ c ∈ componentD X i ∧ adjI n e c = true := by
      intro a' ca' e he
      rcases ca' e he with ⟨c, hc, hadj⟩
      exact ⟨c, hcompR i hFi hib hRi c hc, hgrow i hFi hib hRi c hc, hadj⟩
    have ⟨xa1, xa2⟩ := xfer i a (gd a ha ca) hea (cx a ca)
    have ⟨xb1, xb2⟩ := xfer i b (gd b hb cb) heb (cx b cb)
    exact ⟨a, b, ha, hb, hab, xa1, xb1, xa2, xb2⟩
  have twoF : ∀ i, F i = true → Rp i → Two i := by
    intro i hFi hRi
    rcases hF.pre.stone i hFi with hib | hiq
    · exact twoB i hFi hib hRi
    · rcases hF.pre.qholes i hFi hiq with ⟨j, hjb, hFj, hjk, hadj⟩ | ⟨a, b, ha, hb, hab, hea, heb, ca, cb⟩
      · -- a black stone of F next to the q-stone: the same X-component
        have hRj : Rp j := Reg.step hRi hjb (hnotS_F j hFj) hadj
        have hjX : j ∈ componentD X i :=
          (componentD_mem_iff X i .b (hXi i hFi hRi) j).mpr
            (ConnK.step ConnK.refl hjb (hXi j hFj hRj) hadj)
        have hsame := componentD_eq_mem X i j .b hRi.board (hXi i hFi hRi) hjX
        rcases twoB j hFj hjk hRj with ⟨a, b, ha, hb, hab, xa, xb, ca, cb⟩
        refine ⟨a, b, ha, hb, hab, xa, xb, ?_, ?_⟩
        · intro e he; rcases ca e he with ⟨c, hc, h⟩; exact ⟨c, (hsame c).mp hc, h⟩
        · intro e he; rcases cb e he with ⟨c, hc, h⟩; exact ⟨c, (hsame c).mp hc, h⟩
      · -- the q-stone's own holes: each point is next to the q-stone, in the X-component
        have hiX : i ∈ componentD X i := componentD_mem_self X i .b (hXi i hFi hRi)
        have gd : ∀ a', a' ≠ 0 → (∀ e, H e = a' → adjI n e i = true) → GoodQ P F H a' :=
          fun a' ha' ca' => ⟨ha', i, hFi, Or.inr ⟨hiq, ca'⟩⟩
        have cx : ∀ a', (∀ e, H e = a' → adjI n e i = true) →
            ∀ e, H e = a' → ∃ c, Rp c ∧ c ∈ componentD X i ∧ adjI n e c = true :=
          fun a' ca' e he => ⟨i, hRi, hiX, ca' e he⟩
        have ⟨xa1, xa2⟩ := xfer i a (gd a ha ca) hea (cx a ca)
        have ⟨xb1, xb2⟩ := xfer i b (gd b hb cb) heb (cx b cb)
        exact ⟨a, b, ha, hb, hab, xa1, xb1, xa2, xb2⟩
  have hal : Alive X F' H' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · -- board
      intro q hq
      rcases (hF' q).mp hq with ⟨i, hFi, hRi, hqc⟩
      exact ConnK_board hRi.board ((componentD_mem_iff X i .b (hXi i hFi hRi) q).mp hqc)
    · -- stone
      intro q hq
      exact Or.inl (hF'k q hq)
    · -- qcl
      intro i j hi hk
      rw [hF'k i hi] at hk
      exact absurd hk (by decide)
    · -- bcl
      intro i j hi hk
      rw [hF'k i hi] at hk
      exact absurd hk (by decide)
    · -- holeB
      intro e he
      exact ((hZ e).mp (hH'z e he)).1.board
    · -- holeOut
      intro e he
      cases h : F' e with
      | false => rfl
      | true =>
        have h1 := hF'k e h
        rw [hXz e (hH'z e he)] at h1
        exact absurd h1 (by simp)
    · -- holeNb
      intro e q he hqb hadj
      have hze := hH'z e he
      rcases hZnb e hze q hqb hadj with ⟨hRq, hFq | hHq⟩
      · left
        exact (hF' q).mpr ⟨q, hFq, hRq,
          componentD_mem_self X q .b (hXi q hFq hRq)⟩
      · right
        have hg : GoodQ P F H (H q) := by rw [hHq]; exact ((hZ e).mp hze).2
        have hzq : Z q = true := (hZ q).mpr ⟨hRq, hg⟩
        rw [hH'eq q hzq, hH'eq e hze, hHq]
    · -- bholes
      intro q hq _
      rcases (hF' q).mp hq with ⟨i, hFi, hRi, hqc⟩
      have hsame := componentD_eq_mem X i q .b hRi.board (hXi i hFi hRi) hqc
      rcases twoF i hFi hRi with ⟨a, b, ha, hb, hab, xa, xb, ca, cb⟩
      refine ⟨a, b, ha, hb, hab, xa, xb, ?_, ?_⟩
      · intro e he; rcases ca e he with ⟨c, hc, h⟩; exact ⟨c, (hsame c).mpr hc, h⟩
      · intro e he; rcases cb e he with ⟨c, hc, h⟩; exact ⟨c, (hsame c).mpr hc, h⟩
    · -- qholes
      intro i hi hk
      rw [hF'k i hi] at hk
      exact absurd hk (by decide)
    · -- kinds
      intro e he
      exact Or.inl (hXz e (hH'z e he))
    · -- room
      intro e he
      exact ⟨e, rfl, hXz e (hH'z e he)⟩
  refine ⟨B, Z, hB, ?_, F', H', hal, ?_⟩
  · intro q hq
    have hRq := ((hZ q).mp hq).1
    refine ⟨(hB q).mpr hRq, ?_⟩
    intro r hrb hadj
    exact (hZnb q hq r hrb hadj).1
  · exact (hF' p).mpr ⟨p, hp, hRp, componentD_mem_self X p .b (hXi p hp hRp)⟩

/-- **The same, for a run.** From a position D (q-stones allowed),
    Black moves alone (a run of White alone on the color-swapped
    display); A, alive for White on D, stays alive, and its white stones
    stay white. The zones are cut by S, the white stones of A on D. A
    point of an alive set of Black at the end lies in an open zone of D. -/
theorem noRobQ_run {D : Display n} (hwD : WFD D)
    {A : Nat → Bool} {HA : Nat → Nat} (hA : Alive (swapD D) A HA)
    (t : Nat) (ht : 0 < t) (ms : List (Option Nat)) (hL : LegalRun (swapD D) t ms)
    {F : Nat → Bool} {H : Nat → Nat} (hF : Alive (swapD (whiteRun (swapD D) t ms)) F H)
    {p : Nat} (hp : F p = true) :
    Open D (fun i => A i && decide (kindAt D i = some .w)) p := by
  have hrun := alive_white_run ms (swapD D) t (swapD_wfd hwD) ht hA hL
  have hAP : Alive (swapD (swapD (whiteRun (swapD D) t ms))) A HA := by
    rw [swapD_swapD]
    exact hrun.1
  refine noRobQ hwD hAP ?_ hF hp
  intro i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  refine ⟨hi.1, ?_⟩
  have hb : kindAt (swapD D) i = some .b := kind_swap_b.mpr hi.2
  have hq := hrun.2 i hi.1 hb
  rw [kindAt_swapD, hq]
  rfl

end SgoMate
