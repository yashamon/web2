/- SgoLife.lean — life at the end of the game.

   Let F be a set of black stones and q-stones. A *hole* is a set of
   intersections outside F, empty or holding white stones, at least one
   of them empty, such that every neighbor of the hole on the board is
   in the hole or in F. Different holes are disjoint. F is *alive* when
   (1) F holds whole q-components, and every black stone adjacent to a
       q-stone of F is in F;
   (2) every black stone of F has two holes, every intersection of which
       is adjacent to its component;
   (3) every q-stone of F is adjacent to a black stone of F, or has two
       holes, every intersection of which is adjacent to it.
   An eye is a hole of one intersection.

   `alive_white_turn`: through any turn t ≥ 1 in which Black passes and
   White passes or plays on an empty intersection, an alive set stays
   alive with the same holes, and its black stones stay black.
   `alive_white_run`: the same for any run of such turns. So White alone
   never captures a black stone of an alive set and never turns a
   q-stone of it white.
   `alive_black_turn`: the same for White's sets, by the color swap.
   `build`, `build_white`: building. Let a set of empty intersections
   be given, and let F be alive on the display with black stones on
   them. If Black plays them, in any order, White passing, then F is
   alive at the end. The invariant: F is alive on the display with the
   rest filled in (`Plan`). No stone of Black is lost on the way,
   because each of his groups touches a point still to be played or the
   empty intersection of a hole.
   `aliveB`, `aliveB_sound`: a checker for given lists, proved sound.
   `crossB_alive`, `crossQ_alive`, `twoRooms_alive`, `twoRoomsW_alive`:
   the definition is not empty; holes of two intersections; a hole that
   holds a white stone.
   `twoHalves_taken`: condition (2) cannot be weakened to "the black
   stones and the q-stones form a connected set with two holes".
   `bentThree_taken`: nor can "every intersection of the hole is
   adjacent to the component" be dropped.
   `twoRings_taken`, `plusAndEye_taken` (SgoLifeEx): the same two points
   away from the edge. Two black rings joined by a q-stone, and one
   black group with a hole of five intersections and an eye, are both
   taken by White alone.

   The proof of the turn. While a hole has an empty intersection after
   White's stone, nothing changes for F. When White fills the last empty
   intersection of a hole, its white stones are trapped, and they are
   captured by Conditions 1, 2 and 4 of def_captured, because no stone
   of F is trapped by White: each has its other hole. One round of the
   reduction empties the hole and leaves F alive (`Filled.round`). Every
   round keeps an alive set alive (`round`, `alive_basicCap`), so the
   capture fixpoint and the stages do (`capFix_alive`, `stages_alive`).

   Everything is on the display calculus of SgoDisplay: placeJoint,
   Conditions 1-5, basicCap, capFix, stages, resolveTurn. Turns are
   numbered from 1 (SgoDelta), so t ≥ 1 is no restriction.

   Each alive set is kept by itself, so a stone that lies in some alive
   set is safe; no union theorem is needed.

   Not here: the converse. A stone in no alive set can still be safe
   (standoffs of trapped groups).
-/
import SgoBridge
import SgoSwap

open SgoGo SgoDisplay SgoInv SgoSwap

namespace SgoLife

variable {n : Nat}

/-! ### The definition

The holes are given by a labelling H of the intersections: H e = 0 for
an intersection in no hole, and the intersections with the same label
a ≠ 0 form the hole a. So different holes are disjoint. -/

/-- The conditions that do not read what the holes hold. -/
structure Pre (D : Display n) (F : Nat → Bool) (H : Nat → Nat) : Prop where
  board : ∀ i, F i = true → i ∈ allIdx n
  stone : ∀ i, F i = true → kindAt D i = some .b ∨ kindAt D i = some .r
  qcl : ∀ i j, F i = true → kindAt D i = some .r → j ∈ allIdx n →
    kindAt D j = some .r → adjI n j i = true → F j = true
  bcl : ∀ i j, F i = true → kindAt D i = some .r → j ∈ allIdx n →
    kindAt D j = some .b → adjI n j i = true → F j = true
  holeB : ∀ e, H e ≠ 0 → e ∈ allIdx n
  holeOut : ∀ e, H e ≠ 0 → F e = false
  holeNb : ∀ e q, H e ≠ 0 → q ∈ allIdx n → adjI n q e = true →
    F q = true ∨ H q = H e
  bholes : ∀ i, F i = true → kindAt D i = some .b →
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (∃ e, H e = a) ∧ (∃ e, H e = b) ∧
      (∀ e, H e = a → ∃ p, p ∈ componentD D i ∧ adjI n e p = true) ∧
      (∀ e, H e = b → ∃ p, p ∈ componentD D i ∧ adjI n e p = true)
  qholes : ∀ i, F i = true → kindAt D i = some .r →
    (∃ j, j ∈ allIdx n ∧ F j = true ∧ kindAt D j = some .b ∧ adjI n j i = true) ∨
    (∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (∃ e, H e = a) ∧ (∃ e, H e = b) ∧
      (∀ e, H e = a → adjI n e i = true) ∧ (∀ e, H e = b → adjI n e i = true))

/-- F is alive on D with the holes H. -/
structure Alive (D : Display n) (F : Nat → Bool) (H : Nat → Nat) : Prop where
  pre : Pre D F H
  kinds : ∀ e, H e ≠ 0 → kindAt D e = none ∨ kindAt D e = some .w
  room : ∀ e, H e ≠ 0 → ∃ e', H e' = H e ∧ kindAt D e' = none

/-! ### Small readers -/

theorem mem_allIdx {q : Nat} : q ∈ allIdx n ↔ q < n*n := by
  unfold allIdx
  exact List.mem_range

theorem get_none_of_kind {D : Display n} {p : Nat} (h : kindAt D p = none) :
    D.get p = none := by
  unfold kindAt at h
  cases hg : D.get p with
  | none => rfl
  | some c => rw [hg] at h; exact absurd h (by simp)

theorem occ_false_of_kind {D : Display n} {p : Nat} (h : kindAt D p = none) :
    occD D p = false :=
  (occD_false_iff D p).mpr (get_none_of_kind h)

theorem kind_of_get {D E : Display n} {p : Nat} (h : D.get p = E.get p) :
    kindAt D p = kindAt E p := by
  unfold kindAt
  rw [h]

/-- A stone of a captured set has the captured kind. -/
theorem cap_kind {D : Display n} {t : Nat} {k : DKind} {x : Nat}
    (hx : x ∈ capturedOf D t k) : kindAt D x = some k := by
  rcases (mem_capturedOf D t k x).mp hx with ⟨p, _, hkp, _, hxp⟩
  exact componentD_kind D p k hkp x hxp

/-- A stone of a captured set lies on the board. -/
theorem cap_board {D : Display n} {t : Nat} {k : DKind} {x : Nat}
    (hx : x ∈ capturedOf D t k) : x ∈ allIdx n := by
  rcases (mem_capturedOf D t k x).mp hx with ⟨p, hpb, hkp, _, hxp⟩
  exact ConnK_board hpb ((componentD_mem_iff D p k hkp x).mp hxp)

/-- The component of a stone of a captured set has no liberties. -/
theorem cap_nolib {D : Display n} {t : Nat} {k : DKind} {x : Nat}
    (hx : x ∈ capturedOf D t k) : noLibD D (componentD D x) = true := by
  rcases (mem_capturedOf D t k x).mp hx with ⟨p, hpb, hkp, hcap, hxp⟩
  rw [noLibD_congr D (componentD D x) (componentD D p)
    (componentD_eq_mem D p x k hpb hkp hxp)]
  exact noLibD_of_isCaptured hcap

/-- Reading one round of the capture reduction (q-stones allowed). -/
theorem basicCap_get' (D : Display n) (t p : Nat) (hp : p < n*n) :
    (basicCap D t).get p =
      if (capturedOf D t .b ++ capturedOf D t .w).contains p then none
      else if kindAt D p == some .r && (capturedOf D t .w).any (fun q => adjI n p q) then
        (D.get p).map fun cell => (DKind.b, cell.2)
      else if kindAt D p == some .r && (capturedOf D t .b).any (fun q => adjI n p q) then
        (D.get p).map fun cell => (DKind.w, cell.2)
      else D.get p := by
  simp only [basicCap]
  rw [get_map_range, if_pos hp]

/-- A board cell that is not captured and holds no q-stone is unchanged. -/
theorem basicCap_keep (D : Display n) (t p : Nat) (hp : p < n*n)
    (hb : p ∉ capturedOf D t .b) (hw : p ∉ capturedOf D t .w)
    (hr : kindAt D p ≠ some .r) : (basicCap D t).get p = D.get p := by
  rw [basicCap_get' D t p hp]
  have h1 : (capturedOf D t .b ++ capturedOf D t .w).contains p = false := by
    cases hc : (capturedOf D t .b ++ capturedOf D t .w).contains p
    · rfl
    · rcases List.mem_append.mp (List.contains_iff_mem.mp hc) with h | h
      · exact absurd h hb
      · exact absurd h hw
  have h2 : (kindAt D p == some DKind.r) = false := by
    cases hc : (kindAt D p == some DKind.r)
    · rfl
    · exact absurd (beq_iff_eq.mp hc) hr
  simp [hb, hw, h2]

/-- What one round does to a board cell: it is captured; or it is a
    q-stone next to a captured white stone and turns black; or a q-stone
    next to a captured black stone and turns white; or it is unchanged. -/
theorem basicCap_cases (D : Display n) (t p : Nat) (hp : p < n*n) :
    ((p ∈ capturedOf D t .b ∨ p ∈ capturedOf D t .w) ∧ (basicCap D t).get p = none) ∨
    (kindAt D p = some .r ∧ (∃ q, q ∈ capturedOf D t .w ∧ adjI n p q = true) ∧
      kindAt (basicCap D t) p = some .b) ∨
    (kindAt D p = some .r ∧ (∃ q, q ∈ capturedOf D t .b ∧ adjI n p q = true) ∧
      kindAt (basicCap D t) p = some .w) ∨
    (basicCap D t).get p = D.get p := by
  have hg := basicCap_get' D t p hp
  cases h1 : (capturedOf D t .b ++ capturedOf D t .w).contains p
  · rw [h1] at hg
    simp only [Bool.false_eq_true, if_false] at hg
    cases h2 : (kindAt D p == some DKind.r && (capturedOf D t .w).any (fun q => adjI n p q))
    · rw [h2] at hg
      simp only [Bool.false_eq_true, if_false] at hg
      cases h3 : (kindAt D p == some DKind.r && (capturedOf D t .b).any (fun q => adjI n p q))
      · rw [h3] at hg
        simp only [Bool.false_eq_true, if_false] at hg
        exact Or.inr (Or.inr (Or.inr hg))
      · rw [h3, if_pos rfl] at hg
        have h3' := (Bool.and_eq_true _ _).mp h3
        have hk : kindAt D p = some .r := beq_iff_eq.mp h3'.1
        rcases List.any_eq_true.mp h3'.2 with ⟨q, hq, hadj⟩
        refine Or.inr (Or.inr (Or.inl ⟨hk, ⟨q, hq, hadj⟩, ?_⟩))
        unfold kindAt at hk ⊢
        rw [hg]
        cases hc : D.get p with
        | none => rw [hc] at hk; exact absurd hk (by simp)
        | some c => rfl
    · rw [h2, if_pos rfl] at hg
      have h2' := (Bool.and_eq_true _ _).mp h2
      have hk : kindAt D p = some .r := beq_iff_eq.mp h2'.1
      rcases List.any_eq_true.mp h2'.2 with ⟨q, hq, hadj⟩
      refine Or.inr (Or.inl ⟨hk, ⟨q, hq, hadj⟩, ?_⟩)
      unfold kindAt at hk ⊢
      rw [hg]
      cases hc : D.get p with
      | none => rw [hc] at hk; exact absurd hk (by simp)
      | some c => rfl
  · rw [h1, if_pos rfl] at hg
    exact Or.inl ⟨List.mem_append.mp (List.contains_iff_mem.mp h1), hg⟩

theorem kind_none_of_get {D : Display n} {p : Nat} (h : D.get p = none) :
    kindAt D p = none := by
  unfold kindAt
  rw [h]
  rfl

/-- No round creates a q-stone. -/
theorem basicCap_kind_r (D : Display n) (t p : Nat)
    (h : kindAt (basicCap D t) p = some .r) : kindAt D p = some .r := by
  by_cases hp : p < n*n
  · rcases basicCap_cases D t p hp with ⟨_, hg⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | hg
    · rw [kind_none_of_get hg] at h; exact absurd h (by simp)
    · rw [hk] at h; exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
    · rw [← kind_of_get hg]; exact h
  · rw [kind_none_of_get (basicCap_get_oob D t p hp)] at h; exact absurd h (by simp)

/-- A black stone after a round was a black stone or a q-stone. -/
theorem basicCap_kind_b (D : Display n) (t p : Nat)
    (h : kindAt (basicCap D t) p = some .b) :
    kindAt D p = some .b ∨ kindAt D p = some .r := by
  by_cases hp : p < n*n
  · rcases basicCap_cases D t p hp with ⟨_, hg⟩ | ⟨hr, _, _⟩ | ⟨_, _, hk⟩ | hg
    · rw [kind_none_of_get hg] at h; exact absurd h (by simp)
    · exact Or.inr hr
    · rw [hk] at h; exact absurd h (by decide)
    · exact Or.inl (by rw [← kind_of_get hg]; exact h)
  · rw [kind_none_of_get (basicCap_get_oob D t p hp)] at h; exact absurd h (by simp)

/-- An empty intersection stays empty through a round. -/
theorem basicCap_kind_none (D : Display n) (t p : Nat)
    (h : kindAt D p = none) : kindAt (basicCap D t) p = none := by
  by_cases hp : p < n*n
  · rcases basicCap_cases D t p hp with ⟨_, hg⟩ | ⟨hr, _, _⟩ | ⟨hr, _, _⟩ | hg
    · exact kind_none_of_get hg
    · rw [h] at hr; exact absurd hr (by simp)
    · rw [h] at hr; exact absurd hr (by simp)
    · rw [kind_of_get hg]; exact h
  · exact kind_none_of_get (basicCap_get_oob D t p hp)

/-! ### One round of the capture reduction -/

/-- A black stone whose component has a liberty stays black through a
    round, with its whole component. -/
theorem black_stays (D : Display n) (t i : Nat) (hib : i ∈ allIdx n)
    (hk : kindAt D i = some .b)
    (hlib : noLibD D (componentD D i) = false) (q : Nat)
    (hq : q ∈ componentD D i) : kindAt (basicCap D t) q = some .b := by
  have hqk : kindAt D q = some .b := componentD_kind D i .b hk q hq
  have hqb : q ∈ allIdx n :=
    ConnK_board hib ((componentD_mem_iff D i .b hk q).mp hq)
  have hnb : q ∉ capturedOf D t .b := by
    intro hc
    have h1 := cap_nolib hc
    rw [noLibD_congr D (componentD D q) (componentD D i)
      (componentD_eq_mem D i q .b hib hk hq), hlib] at h1
    exact Bool.noConfusion h1
  have hnw : q ∉ capturedOf D t .w := by
    intro hc
    have h1 := cap_kind hc
    rw [hqk] at h1
    exact absurd h1 (by decide)
  have hg := basicCap_keep D t q (mem_allIdx.mp hqb) hnb hnw
    (by rw [hqk]; decide)
  rw [kind_of_get hg]
  exact hqk

theorem conn_stays (D : Display n) (t i : Nat) (hib : i ∈ allIdx n)
    (hk : kindAt D i = some .b)
    (hlib : noLibD D (componentD D i) = false) {q : Nat}
    (hc : ConnK D .b i q) : ConnK (basicCap D t) .b i q := by
  induction hc with
  | refl => exact ConnK.refl
  | step hc' hqi hqk hadj ih =>
    exact ConnK.step ih hqi
      (black_stays D t i hib hk hlib _
        ((componentD_mem_iff D i .b hk _).mpr (ConnK.step hc' hqi hqk hadj))) hadj

theorem conn_keep {X X' : Display n} {i : Nat} (hk : kindAt X i = some .b)
    (hb : ∀ q, q ∈ componentD X i → kindAt X' q = some .b) {q : Nat}
    (hc : ConnK X .b i q) : ConnK X' .b i q := by
  induction hc with
  | refl => exact ConnK.refl
  | step hc' hqi hqk hadj ih =>
    exact ConnK.step ih hqi
      (hb _ ((componentD_mem_iff X i .b hk _).mpr (ConnK.step hc' hqi hqk hadj))) hadj

/-- The step. Let the structural conditions hold on X, the holes
    holding only white stones. Let X' be a display in which: the
    components of the black stones of F are still black; the q-stones
    of F are q-stones or black; every q-stone was one; every black stone
    was black or a q-stone; every hole has an empty intersection. Then F
    is alive on X'. -/
theorem alive_step {X X' : Display n} {F : Nat → Bool} {H : Nat → Nat}
    (hP : Pre X F H)
    (hK : ∀ e, H e ≠ 0 → kindAt X e = none ∨ kindAt X e = some .w)
    (hb : ∀ i, F i = true → kindAt X i = some .b →
      ∀ q, q ∈ componentD X i → kindAt X' q = some .b)
    (hq : ∀ i, F i = true → kindAt X i = some .r →
      kindAt X' i = some .r ∨ kindAt X' i = some .b)
    (hr : ∀ p, kindAt X' p = some .r → kindAt X p = some .r)
    (hbb : ∀ p, kindAt X' p = some .b →
      kindAt X p = some .b ∨ kindAt X p = some .r)
    (hR : ∀ e, H e ≠ 0 → ∃ e', H e' = H e ∧ kindAt X' e' = none) :
    Alive X' F H := by
  have hbs : ∀ i, F i = true → kindAt X i = some .b → kindAt X' i = some .b :=
    fun i hF hk => hb i hF hk i (componentD_mem_self X i .b hk)
  -- the holes of a stone that was black on X
  have hbe : ∀ i, F i = true → kindAt X i = some .b →
      ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (∃ e, H e = a) ∧ (∃ e, H e = b) ∧
        (∀ e, H e = a → ∃ p, p ∈ componentD X' i ∧ adjI n e p = true) ∧
        (∀ e, H e = b → ∃ p, p ∈ componentD X' i ∧ adjI n e p = true) := by
    intro i hF hk
    have hk' := hbs i hF hk
    have tr : ∀ p, p ∈ componentD X i → p ∈ componentD X' i := fun p hp =>
      (componentD_mem_iff X' i .b hk' p).mpr
        (conn_keep hk (hb i hF hk) ((componentD_mem_iff X i .b hk p).mp hp))
    rcases hP.bholes i hF hk with ⟨a, b, ha, hb', hab, xa, xb, ca, cb⟩
    refine ⟨a, b, ha, hb', hab, xa, xb, ?_, ?_⟩
    · intro e he
      rcases ca e he with ⟨p, hp, hadj⟩
      exact ⟨p, tr p hp, hadj⟩
    · intro e he
      rcases cb e he with ⟨p, hp, hadj⟩
      exact ⟨p, tr p hp, hadj⟩
  refine ⟨⟨hP.board, ?_, ?_, ?_, hP.holeB, hP.holeOut, hP.holeNb, ?_, ?_⟩, ?_, hR⟩
  · intro i hF
    rcases hP.stone i hF with hk | hk
    · exact Or.inl (hbs i hF hk)
    · rcases hq i hF hk with h | h
      · exact Or.inr h
      · exact Or.inl h
  · intro i j hF hk hj hkj hadj
    exact hP.qcl i j hF (hr i hk) hj (hr j hkj) hadj
  · intro i j hF hk hj hkj hadj
    rcases hbb j hkj with h | h
    · exact hP.bcl i j hF (hr i hk) hj h hadj
    · exact hP.qcl i j hF (hr i hk) hj h hadj
  · intro i hF hk'
    rcases hbb i hk' with hk | hk
    · exact hbe i hF hk
    · -- a q-stone of F that turned black
      have hib := hP.board i hF
      rcases hP.qholes i hF hk with
        ⟨j, hjb, hFj, hkj, hadj⟩ | ⟨a, b, ha, hb', hab, xa, xb, ca, cb⟩
      · have hkj' := hbs j hFj hkj
        have hij : i ∈ componentD X' j :=
          componentD_maximal X' j .b hkj' i hib hk' j
            (componentD_mem_self X' j .b hkj') (adjI_symm hadj)
        have heq := componentD_eq_mem X' j i .b hjb hkj' hij
        rcases hbe j hFj hkj with ⟨a, b, ha, hb', hab, xa, xb, ca, cb⟩
        refine ⟨a, b, ha, hb', hab, xa, xb, ?_, ?_⟩
        · intro e he
          rcases ca e he with ⟨p, hp, hadj'⟩
          exact ⟨p, (heq p).mpr hp, hadj'⟩
        · intro e he
          rcases cb e he with ⟨p, hp, hadj'⟩
          exact ⟨p, (heq p).mpr hp, hadj'⟩
      · have hself := componentD_mem_self X' i .b hk'
        exact ⟨a, b, ha, hb', hab, xa, xb, fun e he => ⟨i, hself, ca e he⟩,
          fun e he => ⟨i, hself, cb e he⟩⟩
  · intro i hF hk'
    have hk := hr i hk'
    rcases hP.qholes i hF hk with ⟨j, hjb, hFj, hkj, hadj⟩ | h
    · exact Or.inl ⟨j, hjb, hFj, hbs j hFj hkj, hadj⟩
    · exact Or.inr h
  · -- a hole holds no black stone and no q-stone on X'
    intro e he
    cases hc : kindAt X' e with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | w => exact Or.inr rfl
      | b =>
        rcases hbb e hc with h | h <;> rcases hK e he with h' | h' <;>
          (rw [h'] at h; exact absurd h (by decide))
      | r =>
        have h := hr e hc
        rcases hK e he with h' | h' <;> (rw [h'] at h; exact absurd h (by decide))

/-- A q-stone, none of whose adjacent black stones is trapped, is a
    q-stone or a black stone after a round. -/
theorem q_stays (D : Display n) (t i : Nat) (hib : i ∈ allIdx n)
    (hk : kindAt D i = some .r)
    (hsafe : ∀ q, q ∈ allIdx n → kindAt D q = some .b → adjI n q i = true →
      noLibD D (componentD D q) = false) :
    kindAt (basicCap D t) i = some .r ∨ kindAt (basicCap D t) i = some .b := by
  rcases basicCap_cases D t i (mem_allIdx.mp hib) with
    ⟨hc | hc, _⟩ | ⟨_, _, h⟩ | ⟨_, ⟨q, hq, hadj⟩, _⟩ | hg
  · have h1 := cap_kind hc; rw [hk] at h1; exact absurd h1 (by decide)
  · have h1 := cap_kind hc; rw [hk] at h1; exact absurd h1 (by decide)
  · exact Or.inr h
  · have h1 := cap_nolib hq
    rw [hsafe q (cap_board hq) (cap_kind hq) (adjI_symm hadj)] at h1
    exact Bool.noConfusion h1
  · exact Or.inl (by rw [kind_of_get hg]; exact hk)

/-- One round. If the structural conditions hold, the holes hold only
    white stones, every black stone of F has a liberty, and every hole
    has an empty intersection after the round, then F is alive after the
    round, and its black stones are still black. -/
theorem round (D : Display n) (F : Nat → Bool) (H : Nat → Nat) (t : Nat)
    (hP : Pre D F H)
    (hK : ∀ e, H e ≠ 0 → kindAt D e = none ∨ kindAt D e = some .w)
    (hlib : ∀ i, F i = true → kindAt D i = some .b →
      noLibD D (componentD D i) = false)
    (hR : ∀ e, H e ≠ 0 → ∃ e', H e' = H e ∧ kindAt (basicCap D t) e' = none) :
    Alive (basicCap D t) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (basicCap D t) i = some .b) := by
  have hb : ∀ i, F i = true → kindAt D i = some .b →
      ∀ q, q ∈ componentD D i → kindAt (basicCap D t) q = some .b :=
    fun i hF hk q hq => black_stays D t i (hP.board i hF) hk (hlib i hF hk) q hq
  have hq : ∀ i, F i = true → kindAt D i = some .r →
      kindAt (basicCap D t) i = some .r ∨ kindAt (basicCap D t) i = some .b :=
    fun i hF hk => q_stays D t i (hP.board i hF) hk (fun q hq hkq hadj =>
      hlib q (hP.bcl i q hF hk hq hkq hadj) hkq)
  exact ⟨alive_step hP hK hb hq (basicCap_kind_r D t) (basicCap_kind_b D t) hR,
    fun i hF hk => hb i hF hk i (componentD_mem_self D i .b hk)⟩

/-- With an empty eye next to its component, a black stone has a liberty. -/
theorem lib_of_eye (D : Display n) (i e p : Nat) (heb : e ∈ allIdx n)
    (he : kindAt D e = none) (hp : p ∈ componentD D i)
    (ha : adjI n e p = true) : noLibD D (componentD D i) = false :=
  (noLibD_eq_false_iff D (componentD D i)).mpr
    ⟨e, heb, occ_false_of_kind he, p, hp, ha⟩

theorem alive_lib {D : Display n} {F : Nat → Bool} {H : Nat → Nat}
    (hA : Alive D F H) :
    ∀ i, F i = true → kindAt D i = some .b →
      noLibD D (componentD D i) = false := by
  intro i hF hk
  rcases hA.pre.bholes i hF hk with ⟨a, _, ha, _, _, ⟨e, he⟩, _, ca, _⟩
  have hne : H e ≠ 0 := by rw [he]; exact ha
  rcases hA.room e hne with ⟨e', he', hemp⟩
  rcases ca e' (he'.trans he) with ⟨p, hp, hadj⟩
  exact lib_of_eye D i e' p (hA.pre.holeB e' (by rw [he']; exact hne)) hemp hp hadj

/-- An alive set stays alive through one round, at any turn. -/
theorem alive_basicCap {D : Display n} {F : Nat → Bool} {H : Nat → Nat}
    (hA : Alive D F H) (t : Nat) :
    Alive (basicCap D t) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (basicCap D t) i = some .b) :=
  round D F H t hA.pre hA.kinds (alive_lib hA) (fun e he =>
    let ⟨e', h1, h2⟩ := hA.room e he
    ⟨e', h1, basicCap_kind_none D t e' h2⟩)

/-! ### The structural conditions read only the black stones and the q-stones -/

theorem pre_congr {D D' : Display n} {F : Nat → Bool} {H : Nat → Nat}
    (hb : ∀ z, kindAt D z = some .b ↔ kindAt D' z = some .b)
    (hr : ∀ z, kindAt D z = some .r ↔ kindAt D' z = some .r)
    (hP : Pre D F H) : Pre D' F H := by
  have comp : ∀ i, kindAt D i = some .b → ∀ q, q ∈ componentD D i →
      q ∈ componentD D' i := fun i hk q hq =>
    (componentD_transport D D' .b (fun z _ => hb z) i hk ((hb i).mp hk) q).mp hq
  refine ⟨hP.board, ?_, ?_, ?_, hP.holeB, hP.holeOut, hP.holeNb, ?_, ?_⟩
  · intro i hF
    rcases hP.stone i hF with h | h
    · exact Or.inl ((hb i).mp h)
    · exact Or.inr ((hr i).mp h)
  · intro i j hF hk hj hkj hadj
    exact hP.qcl i j hF ((hr i).mpr hk) hj ((hr j).mpr hkj) hadj
  · intro i j hF hk hj hkj hadj
    exact hP.bcl i j hF ((hr i).mpr hk) hj ((hb j).mpr hkj) hadj
  · intro i hF hk
    have hk0 := (hb i).mpr hk
    rcases hP.bholes i hF hk0 with ⟨a, b, ha, hb', hab, xa, xb, ca, cb⟩
    refine ⟨a, b, ha, hb', hab, xa, xb, ?_, ?_⟩
    · intro e he
      rcases ca e he with ⟨p, hp, hadj⟩
      exact ⟨p, comp i hk0 p hp, hadj⟩
    · intro e he
      rcases cb e he with ⟨p, hp, hadj⟩
      exact ⟨p, comp i hk0 p hp, hadj⟩
  · intro i hF hk
    rcases hP.qholes i hF ((hr i).mpr hk) with ⟨j, hjb, hFj, hkj, hadj⟩ | h
    · exact Or.inl ⟨j, hjb, hFj, (hb j).mp hkj, hadj⟩
    · exact Or.inr h

/-- Being alive reads only the kinds of the stones. -/
theorem alive_congr {D D' : Display n} {F : Nat → Bool} {H : Nat → Nat}
    (hk : ∀ z, kindAt D z = kindAt D' z) (hA : Alive D F H) : Alive D' F H := by
  refine ⟨pre_congr (fun z => by rw [hk z]) (fun z => by rw [hk z]) hA.pre, ?_, ?_⟩
  · intro e he
    rw [← hk e]
    exact hA.kinds e he
  · intro e he
    rcases hA.room e he with ⟨e', he', hemp⟩
    exact ⟨e', he', by rw [← hk e']; exact hemp⟩

theorem kind_set_self (D : Display n) (hw : WFD D) (j t : Nat) (k : DKind)
    (hj : j ∈ allIdx n) : kindAt (D.set j (some (k, t))) j = some k := by
  have hs : D.cells.size = n*n := hw
  have h : j < D.cells.size := by rw [hs]; exact mem_allIdx.mp hj
  unfold kindAt
  rw [get_set_self D j _ h]
  rfl

theorem kind_set_ne (D : Display n) (j z : Nat) (c : Cell) (h : z ≠ j) :
    kindAt (D.set j c) z = kindAt D z :=
  kind_of_get (get_set_ne D j z c h)

theorem kind_replace_self (D : Display n) (hw : WFD D) (z : Nat) (k k0 : DKind)
    (hz : z ∈ allIdx n) (h : kindAt D z = some k0) :
    kindAt (replaceKind D z k) z = some k := by
  have hs : D.cells.size = n*n := hw
  have hlt : z < D.cells.size := by rw [hs]; exact mem_allIdx.mp hz
  unfold replaceKind
  unfold kindAt at h ⊢
  rw [get_set_self D z _ hlt]
  cases hg : D.get z with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some c => rfl

theorem kind_replace_ne (D : Display n) (z y : Nat) (k : DKind) (h : y ≠ z) :
    kindAt (replaceKind D z k) y = kindAt D y := by
  unfold replaceKind
  exact kind_set_ne D z y _ h

/-- A white stone placed on an empty intersection changes no black
    stone and no q-stone. -/
theorem place_agree (D : Display n) (hw : WFD D) (j t : Nat) (hj : j ∈ allIdx n)
    (he : kindAt D j = none) (k : DKind) (hk : k ≠ .w) (z : Nat) :
    kindAt D z = some k ↔ kindAt (D.set j (some (.w, t))) z = some k := by
  by_cases hz : z = j
  · rw [hz, he, kind_set_self D hw j t .w hj]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd (Option.some.inj h).symm hk
  · rw [kind_set_ne D j z _ hz]

/-! ### White fills a hole -/

theorem conn_hole (D1 : Display n) (H : Nat → Nat) (a0 : Nat)
    (hnb : ∀ e q, H e = a0 → q ∈ allIdx n → adjI n q e = true →
      kindAt D1 q = some .w → H q = a0)
    {e q : Nat} (he : H e = a0) (h : ConnK D1 .w e q) : H q = a0 := by
  induction h with
  | refl => exact he
  | step _ hqi hqk hadj ih => exact hnb _ _ ih hqi hadj hqk

theorem basicCap_captured (D : Display n) (t p : Nat) (hp : p < n*n)
    (h : p ∈ capturedOf D t .b ∨ p ∈ capturedOf D t .w) :
    (basicCap D t).get p = none := by
  rw [basicCap_get' D t p hp]
  have h1 : (capturedOf D t .b ++ capturedOf D t .w).contains p = true :=
    List.contains_iff_mem.mpr (List.mem_append.mpr h)
  rw [h1, if_pos rfl]

/-- The display D1 after White has filled the hole a0 of a set whose
    structural conditions hold on D: the black stones and the q-stones
    are those of D; the hole a0 holds white stones only; every other
    hole has an empty intersection. -/
structure Filled (D D1 : Display n) (F : Nat → Bool) (H : Nat → Nat) (a0 : Nat) :
    Prop where
  pre : Pre D F H
  wfd : WFD D1
  agb : ∀ z, kindAt D z = some .b ↔ kindAt D1 z = some .b
  agr : ∀ z, kindAt D z = some .r ↔ kindAt D1 z = some .r
  ne : a0 ≠ 0
  mem : ∃ e, H e = a0
  white : ∀ e, H e = a0 → kindAt D1 e = some .w
  room : ∀ e, H e ≠ 0 → H e ≠ a0 → ∃ e', H e' = H e ∧ kindAt D1 e' = none
  kinds : ∀ e, H e ≠ 0 → kindAt D1 e = none ∨ kindAt D1 e = some .w

namespace Filled

variable {D D1 : Display n} {F : Nat → Bool} {H : Nat → Nat} {a0 : Nat}

theorem pre1 (h : Filled D D1 F H a0) : Pre D1 F H :=
  pre_congr h.agb h.agr h.pre

/-- Of two different holes, one is not the filled one: it has an empty
    intersection. -/
theorem pick (h : Filled D D1 F H a0) {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (xa : ∃ e, H e = a) (xb : ∃ e, H e = b) :
    (∃ e', H e' = a ∧ kindAt D1 e' = none) ∨
    (∃ e', H e' = b ∧ kindAt D1 e' = none) := by
  by_cases hx : a = a0
  · have hbne : b ≠ a0 := fun h' => hab (hx.trans h'.symm)
    rcases xb with ⟨e, he⟩
    rcases h.room e (by rw [he]; exact hb) (by rw [he]; exact hbne) with ⟨e', he', hemp⟩
    exact Or.inr ⟨e', he'.trans he, hemp⟩
  · rcases xa with ⟨e, he⟩
    rcases h.room e (by rw [he]; exact ha) (by rw [he]; exact hx) with ⟨e', he', hemp⟩
    exact Or.inl ⟨e', he'.trans he, hemp⟩

/-- The black stones of F keep a liberty: in their other hole. -/
theorem lib (h : Filled D D1 F H a0) (i : Nat) (hF : F i = true)
    (hk : kindAt D1 i = some .b) : noLibD D1 (componentD D1 i) = false := by
  have hk0 := (h.agb i).mpr hk
  have tr : ∀ q, q ∈ componentD D i → q ∈ componentD D1 i := fun q hq =>
    (componentD_transport D D1 .b (fun z _ => h.agb z) i hk0 hk q).mp hq
  rcases h.pre.bholes i hF hk0 with ⟨a, b, ha, hb, hab, xa, xb, ca, cb⟩
  rcases h.pick ha hb hab xa xb with ⟨e', he', hemp⟩ | ⟨e', he', hemp⟩
  · rcases ca e' he' with ⟨p, hp, hadj⟩
    exact lib_of_eye D1 i e' p (h.pre.holeB e' (by rw [he']; exact ha)) hemp
      (tr p hp) hadj
  · rcases cb e' he' with ⟨p, hp, hadj⟩
    exact lib_of_eye D1 i e' p (h.pre.holeB e' (by rw [he']; exact hb)) hemp
      (tr p hp) hadj

/-- A neighbor of the filled hole is a stone of F, or a white stone of
    the hole. -/
theorem nb (h : Filled D D1 F H a0) (e q : Nat) (he : H e = a0)
    (hq : q ∈ allIdx n) (hadj : adjI n q e = true) :
    (F q = true ∧ (kindAt D1 q = some .b ∨ kindAt D1 q = some .r)) ∨
    (H q = a0 ∧ kindAt D1 q = some .w) := by
  have hne : H e ≠ 0 := by rw [he]; exact h.ne
  rcases h.pre.holeNb e q hne hq hadj with hF | hH
  · exact Or.inl ⟨hF, h.pre1.stone q hF⟩
  · have hq0 : H q = a0 := hH.trans he
    exact Or.inr ⟨hq0, h.white q hq0⟩

/-- The white component of a stone of the filled hole lies in the hole. -/
theorem comp (h : Filled D D1 F H a0) (e q : Nat) (he : H e = a0)
    (hq : q ∈ componentD D1 e) : H q = a0 := by
  refine conn_hole D1 H a0 ?_ he
    ((componentD_mem_iff D1 e .w (h.white e he) q).mp hq)
  intro e' q' he' hq' hadj hk
  rcases h.nb e' q' he' hq' hadj with ⟨_, h' | h'⟩ | ⟨h', _⟩
  · rw [h'] at hk; exact absurd hk (by decide)
  · rw [h'] at hk; exact absurd hk (by decide)
  · exact h'

/-- Condition 1: it is trapped. -/
theorem nolib (h : Filled D D1 F H a0) (e : Nat) (he : H e = a0) :
    noLibD D1 (componentD D1 e) = true := by
  cases hc : noLibD D1 (componentD D1 e)
  · rcases (noLibD_eq_false_iff D1 _).mp hc with ⟨q, hq, hocc, r, hr, hadj⟩
    rcases h.nb r q (h.comp e r he hr) hq hadj with ⟨_, hk | hk⟩ | ⟨_, hk⟩
    · rw [occD_of_kind hk] at hocc; exact Bool.noConfusion hocc
    · rw [occD_of_kind hk] at hocc; exact Bool.noConfusion hocc
    · rw [occD_of_kind hk] at hocc; exact Bool.noConfusion hocc
  · rfl

/-- No stone of F is trapped by White: a black stone has its other
    hole; a q-stone, read as a black stone, joins a black stone of F or
    has a hole of its own left. -/
theorem not_trapped (h : Filled D D1 F H a0) (z : Nat) (hF : F z = true) :
    stoneTrapped D1 z .w = false := by
  have hzb := h.pre.board z hF
  rcases h.pre1.stone z hF with hk | hk
  · have hl := h.lib z hF hk
    simp [stoneTrapped, hk, DKind.opp, hl]
  · have hkz2 : kindAt (replaceKind D1 z .b) z = some .b :=
      kind_replace_self D1 h.wfd z .b .r hzb hk
    have hsame2 : ∀ y, y ≠ z → kindAt (replaceKind D1 z .b) y = kindAt D1 y :=
      fun y hy => kind_replace_ne D1 z y .b hy
    have hemp2 : ∀ e, kindAt D1 e = none →
        kindAt (replaceKind D1 z .b) e = none := by
      intro e he
      have hez : e ≠ z := by
        intro hez
        rw [hez, hk] at he
        exact absurd he (by simp)
      rw [hsame2 e hez]
      exact he
    have hlib2 : noLibD (replaceKind D1 z .b)
        (componentD (replaceKind D1 z .b) z) = false := by
      have hk0 : kindAt D z = some .r := (h.agr z).mpr hk
      rcases h.pre.qholes z hF hk0 with
        ⟨j, hjb, hFj, hkj, hadj⟩ | ⟨a, b, ha, hb, hab, xa, xb, ca, cb⟩
      · have hag : ∀ y, y ∈ allIdx n → kindAt D y = some .b →
            kindAt (replaceKind D1 z .b) y = some .b := by
          intro y _ hy
          have hy1 := (h.agb y).mp hy
          by_cases hyz : y = z
          · rw [hyz]; exact hkz2
          · rw [hsame2 y hyz]; exact hy1
        have hzj : ConnK (replaceKind D1 z .b) .b z j :=
          ConnK.step ConnK.refl hjb (hag j hjb hkj) hadj
        have join : ∀ p, p ∈ componentD D j →
            p ∈ componentD (replaceKind D1 z .b) z := fun p hp =>
          (componentD_mem_iff _ z .b hkz2 p).mpr
            (ConnK_trans hzj (ConnK_transport D _ .b hag
              ((componentD_mem_iff D j .b hkj p).mp hp)))
        rcases h.pre.bholes j hFj hkj with ⟨a, b, ha, hb, hab, xa, xb, ca, cb⟩
        rcases h.pick ha hb hab xa xb with ⟨e', he', hemp⟩ | ⟨e', he', hemp⟩
        · rcases ca e' he' with ⟨p, hp, hadj'⟩
          exact lib_of_eye _ z e' p (h.pre.holeB e' (by rw [he']; exact ha))
            (hemp2 e' hemp) (join p hp) hadj'
        · rcases cb e' he' with ⟨p, hp, hadj'⟩
          exact lib_of_eye _ z e' p (h.pre.holeB e' (by rw [he']; exact hb))
            (hemp2 e' hemp) (join p hp) hadj'
      · have hself := componentD_mem_self (replaceKind D1 z .b) z .b hkz2
        rcases h.pick ha hb hab xa xb with ⟨e', he', hemp⟩ | ⟨e', he', hemp⟩
        · exact lib_of_eye _ z e' z (h.pre.holeB e' (by rw [he']; exact ha))
            (hemp2 e' hemp) hself (ca e' he')
        · exact lib_of_eye _ z e' z (h.pre.holeB e' (by rw [he']; exact hb))
            (hemp2 e' hemp) hself (cb e' he')
    simp [stoneTrapped, hk, DKind.opp, hlib2]

/-- Every white stone of the filled hole is captured, by Conditions 1,
    2 and 4. -/
theorem captured (h : Filled D D1 F H a0) (t e : Nat) (he : H e = a0) :
    e ∈ capturedOf D1 t .w := by
  have hne : H e ≠ 0 := by rw [he]; exact h.ne
  have hb := h.pre.holeB e hne
  have hw := h.white e he
  refine (mem_capturedOf D1 t .w e).mpr
    ⟨e, hb, hw, ?_, componentD_mem_self D1 e .w hw⟩
  rw [isCaptured_eq_print]
  have c1 : capCond1 D1 (componentD D1 e) = true := h.nolib e he
  have c2 : capCond2 D1 (componentD D1 e) .w = true := by
    unfold capCond2
    show ((allIdx n).filter _).all _ = true
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_filter.mp hr with ⟨hrb, hr2⟩
    have ⟨hrk, hrany⟩ := (Bool.and_eq_true _ _).mp hr2
    have hrk' : kindAt D1 r = some .r := beq_iff_eq.mp hrk
    rcases List.any_eq_true.mp hrany with ⟨q, hq, hadj⟩
    have hFr : F r = true := by
      rcases h.nb q r (h.comp e q he hq) hrb hadj with ⟨hF, _⟩ | ⟨_, hk⟩
      · exact hF
      · rw [hrk'] at hk; exact absurd hk (by decide)
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hX
    have ⟨hAB, hC⟩ := (Bool.and_eq_true _ _).mp hX
    have ⟨hA', hB⟩ := (Bool.and_eq_true _ _).mp hAB
    have ⟨hC1, hC3⟩ := (Bool.and_eq_true _ _).mp hC
    have ⟨_, hnl⟩ := (Bool.and_eq_true _ _).mp hC1
    have hzk : kindAt D1 z = some .b := by
      rcases (Bool.or_eq_true _ _).mp hB with hb' | hw'
      · exact beq_iff_eq.mp hb'
      · exact absurd (beq_iff_eq.mp hw') (bne_iff_ne.mp hC3)
    have hFz := h.pre1.bcl r z hFr hrk' hz hzk hA'
    rw [h.lib z hFz hzk] at hnl
    exact Bool.noConfusion hnl
  have c4 : capCond4 D1 (componentD D1 e) .w = true := by
    unfold capCond4 adjStonesOf
    apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_filter.mp hz with ⟨hzb, hz2⟩
    have ⟨_, hzany⟩ := (Bool.and_eq_true _ _).mp hz2
    rcases List.any_eq_true.mp hzany with ⟨q, hq, hadj⟩
    rcases h.nb q z (h.comp e q he hq) hzb hadj with ⟨hF, _⟩ | ⟨_, hk⟩
    · rw [h.not_trapped z hF]
      simp
    · have hx : (kindAt D1 z == some DKind.w.opp || kindAt D1 z == some DKind.r)
          = false := by
        rw [hk]; decide
      rw [hx]
      rfl
  simp [isCapturedPrint, c1, c2, c4]

/-- One round empties the hole and leaves F alive. -/
theorem round (h : Filled D D1 F H a0) (t : Nat) :
    Alive (basicCap D1 t) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (basicCap D1 t) i = some .b) ∧
    basicCap D1 t ≠ D1 := by
  have hcap : ∀ e, H e = a0 → kindAt (basicCap D1 t) e = none := by
    intro e he
    have hb := h.pre.holeB e (by rw [he]; exact h.ne)
    exact kind_none_of_get (basicCap_captured D1 t e (mem_allIdx.mp hb)
      (Or.inr (h.captured t e he)))
  have hr := SgoLife.round D1 F H t h.pre1 h.kinds h.lib (by
    intro e he
    by_cases hx : H e = a0
    · exact ⟨e, rfl, hcap e hx⟩
    · rcases h.room e he hx with ⟨e', he', hemp⟩
      exact ⟨e', he', basicCap_kind_none D1 t e' hemp⟩)
  refine ⟨hr.1, fun i hF hk => hr.2 i hF ((h.agb i).mp hk), ?_⟩
  intro heq
  rcases h.mem with ⟨e, he⟩
  have h1 := hcap e he
  rw [heq, h.white e he] at h1
  exact absurd h1 (by simp)

end Filled

/-! ### The capture fixpoint and the stages -/

theorem capFix_alive (fuel : Nat) {D : Display n} {F : Nat → Bool} {H : Nat → Nat} (t : Nat)
    (hA : Alive D F H) :
    Alive (capFix fuel D t) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (capFix fuel D t) i = some .b) := by
  induction fuel generalizing D with
  | zero => exact ⟨hA, fun _ _ h => h⟩
  | succ f ih =>
    simp only [capFix]
    split
    · exact ⟨hA, fun _ _ h => h⟩
    · have h1 := alive_basicCap hA t
      have h2 := ih h1.1
      exact ⟨h2.1, fun i hF hk => h2.2 i hF (h1.2 i hF hk)⟩

theorem stages_alive (fuel : Nat) {D : Display n} {F : Nat → Bool} {H : Nat → Nat} (t : Nat)
    (hA : Alive D F H) :
    Alive (stages fuel D t) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (stages fuel D t) i = some .b) := by
  induction fuel generalizing D t with
  | zero => exact ⟨hA, fun _ _ h => h⟩
  | succ f ih =>
    simp only [stages]
    split
    · exact ⟨hA, fun _ _ h => h⟩
    · split
      · exact ⟨hA, fun _ _ h => h⟩
      · have h1 := capFix_alive (n*n+1) t hA
        have h2 := ih (t - 1) h1.1
        exact ⟨h2.1, fun i hF hk => h2.2 i hF (h1.2 i hF hk)⟩

/-- White has filled a hole: the resolution of the turn (t ≥ 1) empties
    it and leaves F alive. -/
theorem Filled.turn {D D1 : Display n} {F : Nat → Bool} {H : Nat → Nat} {a0 : Nat}
    (h : Filled D D1 F H a0) (t : Nat) (ht : 0 < t) (fuel : Nat) :
    Alive (stages (fuel+1) D1 t) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (stages (fuel+1) D1 t) i = some .b) := by
  have hr := h.round t
  have hfix : capFix (n*n+1) D1 t = capFix (n*n) (basicCap D1 t) t := by
    simp only [capFix]
    split
    · next hbeq => exact absurd (eq_of_beq hbeq) hr.2.2
    · rfl
  have hc := capFix_alive (n*n) t hr.1
  have hne : capFix (n*n+1) D1 t ≠ D1 := by
    intro heq
    rcases h.mem with ⟨e, he⟩
    have hA1 : Alive (capFix (n*n+1) D1 t) F H := by rw [hfix]; exact hc.1
    rw [heq] at hA1
    rcases hA1.room e (by rw [he]; exact h.ne) with ⟨e', he', hemp⟩
    rw [h.white e' (he'.trans he)] at hemp
    exact absurd hemp (by simp)
  have hst : stages (fuel+1) D1 t = stages fuel (capFix (n*n+1) D1 t) (t - 1) := by
    simp only [stages]
    split
    · next ht0 =>
      have h0 : t = 0 := by simpa using ht0
      exact absurd h0 (Nat.ne_of_gt ht)
    · split
      · next hbeq => exact absurd (eq_of_beq hbeq) hne
      · rfl
  rw [hst, hfix]
  have hs := stages_alive fuel (t - 1) hc.1
  exact ⟨hs.1, fun i hF hk => hs.2 i hF (hc.2 i hF (hr.2.1 i hF hk))⟩

/-! ### A turn in which Black passes -/

/-- A white stone on an empty intersection, outside the holes or in a
    hole that has another empty intersection, leaves the alive set
    alive. -/
theorem alive_place {D : Display n} {F : Nat → Bool} {H : Nat → Nat} (hw : WFD D)
    (hA : Alive D F H) (j t : Nat) (hj : j ∈ allIdx n)
    (he : kindAt D j = none)
    (hx : H j = 0 ∨ ∃ e2, e2 ≠ j ∧ H e2 = H j ∧ kindAt D e2 = none) :
    Alive (D.set j (some (.w, t))) F H := by
  refine ⟨pre_congr (place_agree D hw j t hj he .b (by decide))
    (place_agree D hw j t hj he .r (by decide)) hA.pre, ?_, ?_⟩
  · intro e hne
    by_cases hej : e = j
    · rw [hej]; exact Or.inr (kind_set_self D hw j t .w hj)
    · rw [kind_set_ne D j e _ hej]; exact hA.kinds e hne
  · intro e hne
    rcases hA.room e hne with ⟨e', he', hemp⟩
    by_cases hej : e' = j
    · rcases hx with h0 | ⟨e2, h2, h2H, h2e⟩
      · rw [hej, h0] at he'
        exact absurd he'.symm hne
      · refine ⟨e2, ?_, ?_⟩
        · rw [h2H, ← hej]; exact he'
        · rw [kind_set_ne D j e2 _ h2]; exact h2e
    · exact ⟨e', he', by rw [kind_set_ne D j e' _ hej]; exact hemp⟩

/-- A white stone on the last empty intersection of a hole. -/
theorem filled_of_set {D : Display n} {F : Nat → Bool} {H : Nat → Nat} (hw : WFD D)
    (hA : Alive D F H) (j t : Nat) (hj : j ∈ allIdx n) (he : kindAt D j = none)
    (h0 : H j ≠ 0)
    (hlast : ¬ ∃ e2, e2 ≠ j ∧ H e2 = H j ∧ kindAt D e2 = none) :
    Filled D (D.set j (some (.w, t))) F H (H j) := by
  refine ⟨hA.pre, ?_, place_agree D hw j t hj he .b (by decide),
    place_agree D hw j t hj he .r (by decide), h0, ⟨j, rfl⟩, ?_, ?_, ?_⟩
  · have hs : D.cells.size = n*n := hw
    show (D.set j (some (DKind.w, t))).cells.size = n*n
    rw [set_size]
    exact hs
  · intro e heq
    by_cases hej : e = j
    · rw [hej]; exact kind_set_self D hw j t .w hj
    · rw [kind_set_ne D j e _ hej]
      rcases hA.kinds e (by rw [heq]; exact h0) with hk | hk
      · exact absurd ⟨e, hej, heq, hk⟩ hlast
      · exact hk
  · intro e hne hne2
    rcases hA.room e hne with ⟨e', he', hemp⟩
    have hej : e' ≠ j := by
      intro hh
      rw [hh] at he'
      exact hne2 he'.symm
    exact ⟨e', he', by rw [kind_set_ne D j e' _ hej]; exact hemp⟩
  · intro e hne
    by_cases hej : e = j
    · rw [hej]; exact Or.inr (kind_set_self D hw j t .w hj)
    · rw [kind_set_ne D j e _ hej]; exact hA.kinds e hne

/-- **Life.** Let F be alive on D with the holes H. Through any turn
    t ≥ 1 in which Black passes and White passes or plays on an empty
    intersection, F stays alive with the same holes, and its black
    stones stay black. -/
theorem alive_white_turn {D : Display n} {F : Nat → Bool} {H : Nat → Nat}
    (hw : WFD D) (hA : Alive D F H) (t : Nat) (ht : 0 < t) (m : Option Nat)
    (hm : ∀ j, m = some j → j ∈ allIdx n ∧ kindAt D j = none) :
    Alive (resolveTurn D t none m) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (resolveTurn D t none m) i = some .b) := by
  unfold resolveTurn
  cases m with
  | none => exact stages_alive (t+1) t hA
  | some j =>
    have ⟨hj, he⟩ := hm j rfl
    have hpj : placeJoint D t none (some j) = D.set j (some (.w, t)) := rfl
    rw [hpj]
    by_cases hx : H j = 0 ∨ ∃ e2, e2 ≠ j ∧ H e2 = H j ∧ kindAt D e2 = none
    · have hA1 := alive_place hw hA j t hj he hx
      have hs := stages_alive (t+1) t hA1
      exact ⟨hs.1, fun i hF hk => hs.2 i hF
        ((place_agree D hw j t hj he .b (by decide) i).mp hk)⟩
    · have h0 : H j ≠ 0 := fun h => hx (Or.inl h)
      have hlast : ¬ ∃ e2, e2 ≠ j ∧ H e2 = H j ∧ kindAt D e2 = none :=
        fun h => hx (Or.inr h)
      exact (filled_of_set hw hA j t hj he h0 hlast).turn t ht t

/-- A run of turns in which Black passes: White's moves in order,
    from turn t on. -/
def whiteRun : Display n → Nat → List (Option Nat) → Display n
  | D, _, [] => D
  | D, t, m :: ms => whiteRun (resolveTurn D t none m) (t+1) ms

/-- Every move of the run is a pass or is played on an intersection
    that is empty when it is played. -/
def LegalRun : Display n → Nat → List (Option Nat) → Prop
  | _, _, [] => True
  | D, t, m :: ms =>
    (∀ j, m = some j → j ∈ allIdx n ∧ kindAt D j = none) ∧
    LegalRun (resolveTurn D t none m) (t+1) ms

/-- **Life, for a run.** White alone never captures a black stone of an
    alive set, never turns a q-stone of it white, and never keeps a stone
    in one of its eyes. -/
theorem alive_white_run {F : Nat → Bool} {H : Nat → Nat} (ms : List (Option Nat)) :
    ∀ (D : Display n) (t : Nat), WFD D → 0 < t → Alive D F H →
    LegalRun D t ms →
    Alive (whiteRun D t ms) F H ∧
    (∀ i, F i = true → kindAt D i = some .b →
      kindAt (whiteRun D t ms) i = some .b) := by
  induction ms with
  | nil =>
    intro D t _ _ hA _
    exact ⟨hA, fun _ _ h => h⟩
  | cons m ms ih =>
    intro D t hw ht hA hL
    have hL' : (∀ j, m = some j → j ∈ allIdx n ∧ kindAt D j = none) ∧
        LegalRun (resolveTurn D t none m) (t+1) ms := hL
    have h1 := alive_white_turn hw hA t ht m hL'.1
    have h2 := ih (resolveTurn D t none m) (t+1)
      (resolveTurn_wfd D t none m hw) (Nat.succ_pos t) h1.1 hL'.2
    exact ⟨h2.1, fun i hF hk => h2.2 i hF (h1.2 i hF hk)⟩

/-! ### The same for White, by the color swap -/

theorem kind_swap_b {D : Display n} {i : Nat} :
    kindAt (swapD D) i = some .b ↔ kindAt D i = some .w := by
  rw [kindAt_swapD]
  cases hc : kindAt D i with
  | none => constructor <;> intro h <;> exact absurd h (by simp)
  | some k => cases k <;> constructor <;> intro h <;> first | rfl | exact absurd h (by decide)

/-- **Life, for White.** A set is alive for White when it is alive on
    the color-swapped display. Through any turn t ≥ 1 in which White
    passes and Black passes or plays on an empty intersection, it stays
    alive for White with the same eyes, and its white stones stay white. -/
theorem alive_black_turn {D : Display n} {F : Nat → Bool} {H : Nat → Nat} (hw : WFD D)
    (hA : Alive (swapD D) F H) (t : Nat) (ht : 0 < t) (m : Option Nat)
    (hm : ∀ j, m = some j → j ∈ allIdx n ∧ kindAt D j = none) :
    Alive (swapD (resolveTurn D t m none)) F H ∧
    (∀ i, F i = true → kindAt D i = some .w →
      kindAt (resolveTurn D t m none) i = some .w) := by
  have hm' : ∀ j, m = some j → j ∈ allIdx n ∧ kindAt (swapD D) j = none := by
    intro j hj
    have ⟨h1, h2⟩ := hm j hj
    exact ⟨h1, by rw [kindAt_swapD, h2]; rfl⟩
  have h := alive_white_turn (swapD_wfd hw) hA t ht m hm'
  rw [resolveTurn_swapD] at h
  exact ⟨h.1, fun i hF hk => kind_swap_b.mp (h.2 i hF (kind_swap_b.mpr hk))⟩

/-! ### Building

A plan is a set P of empty intersections such that F is alive on the
display with black stones on P. Playing a point of the plan keeps the
rest a plan; so does every round of the reduction. -/

/-- The display with the plan filled in: black stones on P. -/
def complete (D : Display n) (P : Nat → Bool) : Display n :=
  ⟨(Array.range (n*n)).map fun p => if P p then some (DKind.b, 0) else D.get p⟩

theorem get_oob (D : Display n) (hw : WFD D) (p : Nat) (hp : ¬ p < n*n) :
    D.get p = none := by
  have hs : D.cells.size = n*n := hw
  unfold Display.get
  simp [Array.getD, hs, hp]

theorem kind_complete (D : Display n) (hw : WFD D) (P : Nat → Bool)
    (hPb : ∀ p, P p = true → p ∈ allIdx n) (p : Nat) :
    kindAt (complete D P) p = if P p = true then some .b else kindAt D p := by
  unfold kindAt complete
  rw [get_map_range]
  by_cases hp : p < n*n
  · rw [if_pos hp]
    by_cases hP : P p = true
    · rw [if_pos hP, if_pos hP]
      rfl
    · rw [if_neg hP, if_neg hP]
  · rw [if_neg hp]
    have hP : ¬ P p = true := fun h => hp (mem_allIdx.mp (hPb p h))
    rw [if_neg hP, get_oob D hw p hp]

/-- P is a plan for F on D. -/
structure Plan (D : Display n) (F : Nat → Bool) (H : Nat → Nat) (P : Nat → Bool) :
    Prop where
  wfd : WFD D
  onB : ∀ p, P p = true → p ∈ allIdx n
  free : ∀ p, P p = true → kindAt D p = none
  alive : Alive (complete D P) F H

namespace Plan

variable {D : Display n} {F : Nat → Bool} {H : Nat → Nat} {P : Nat → Bool}

theorem kind (h : Plan D F H P) (p : Nat) :
    kindAt (complete D P) p = if P p = true then some .b else kindAt D p :=
  kind_complete D h.wfd P h.onB p

theorem kind_off (h : Plan D F H P) {p : Nat} (hp : P p = false) :
    kindAt (complete D P) p = kindAt D p := by
  rw [h.kind p, if_neg (by rw [hp]; exact Bool.false_ne_true)]

theorem kind_on (h : Plan D F H P) {p : Nat} (hp : P p = true) :
    kindAt (complete D P) p = some .b := by
  rw [h.kind p, if_pos hp]

theorem kind_b (h : Plan D F H P) {p : Nat} (hk : kindAt D p = some .b) :
    kindAt (complete D P) p = some .b := by
  rw [h.kind p]
  by_cases hP : P p = true
  · rw [if_pos hP]
  · rw [if_neg hP]
    exact hk

/-- An intersection that is not black on the filled display is off the
    plan. -/
theorem off_of_kind (h : Plan D F H P) {p : Nat}
    (hk : kindAt (complete D P) p ≠ some .b) : P p = false := by
  cases hP : P p
  · rfl
  · exact absurd (h.kind_on hP) hk

theorem kind_cases (h : Plan D F H P) {x : Nat}
    (hk : kindAt (complete D P) x = some .b) :
    P x = true ∨ kindAt D x = some .b := by
  cases hP : P x
  · right
    rw [h.kind_off hP] at hk
    exact hk
  · left
    rfl

/-- Walking on the filled display from a black stone q of D: one stays
    among the black stones of D connected to q, or one meets a point of
    the plan next to them. -/
theorem walk (h : Plan D F H P) {q p : Nat} (hc : ConnK (complete D P) .b q p) :
    ConnK D .b q p ∨ ∃ g z, ConnK D .b q g ∧ P z = true ∧ adjI n z g = true := by
  induction hc with
  | refl => exact Or.inl ConnK.refl
  | step _ hqi hqk hadj ih =>
    rcases ih with ih | ih
    · rcases h.kind_cases hqk with hP | hD
      · exact Or.inr ⟨_, _, ih, hP, hadj⟩
      · exact Or.inl (ConnK.step ih hqi hD hadj)
    · exact Or.inr ih

/-- A black group of D inside the component, on the filled display, of a
    black stone of F has a liberty on D: a point of the plan, or the
    empty intersection of a hole. -/
theorem lib (h : Plan D F H P) (i : Nat) (hF : F i = true)
    (hki : kindAt (complete D P) i = some .b) (q : Nat)
    (hq : q ∈ componentD (complete D P) i) (hkq : kindAt D q = some .b) :
    noLibD D (componentD D q) = false := by
  have hA := h.alive
  have hib := hA.pre.board i hF
  have hqX : kindAt (complete D P) q = some .b := h.kind_b hkq
  have heq := componentD_eq_mem (complete D P) i q .b hib hki hq
  rcases hA.pre.bholes i hF hki with ⟨a, _, ha, _, _, ⟨e0, he0⟩, _, ca, _⟩
  have hne : H e0 ≠ 0 := by rw [he0]; exact ha
  rcases hA.room e0 hne with ⟨e, he, hemp⟩
  rcases ca e (he.trans he0) with ⟨p, hp, hadj⟩
  have heb := hA.pre.holeB e (by rw [he]; exact hne)
  have hempD : kindAt D e = none := by
    have hoff := h.off_of_kind (p := e) (by rw [hemp]; simp)
    rw [h.kind_off hoff] at hemp
    exact hemp
  have hpq : ConnK (complete D P) .b q p :=
    (componentD_mem_iff _ q .b hqX p).mp ((heq p).mpr hp)
  rcases h.walk hpq with hc | ⟨g, z, hc, hz, hzadj⟩
  · exact (noLibD_eq_false_iff D _).mpr
      ⟨e, heb, occ_false_of_kind hempD, p,
        (componentD_mem_iff D q .b hkq p).mpr hc, hadj⟩
  · exact (noLibD_eq_false_iff D _).mpr
      ⟨z, h.onB z hz, occ_false_of_kind (h.free z hz), g,
        (componentD_mem_iff D q .b hkq g).mpr hc, hzadj⟩

/-- One round keeps the plan. -/
theorem round (h : Plan D F H P) (t : Nat) : Plan (basicCap D t) F H P := by
  have hA := h.alive
  have hw' : WFD (basicCap D t) := basicCap_size D t
  have hfree' : ∀ p, P p = true → kindAt (basicCap D t) p = none :=
    fun p hp => basicCap_kind_none D t p (h.free p hp)
  have h' : ∀ p, kindAt (complete (basicCap D t) P) p
      = if P p = true then some .b else kindAt (basicCap D t) p :=
    kind_complete (basicCap D t) hw' P h.onB
  refine ⟨hw', h.onB, hfree', ?_⟩
  refine alive_step hA.pre hA.kinds ?_ ?_ ?_ ?_ ?_
  · -- the black components stay black
    intro i hF hk q hq
    rw [h' q]
    by_cases hP : P q = true
    · rw [if_pos hP]
    · rw [if_neg hP]
      have hkq : kindAt D q = some .b := by
        have h1 := componentD_kind (complete D P) i .b hk q hq
        rw [h.kind q, if_neg hP] at h1
        exact h1
      have hqb : q ∈ allIdx n := ConnK_board (hA.pre.board i hF)
        ((componentD_mem_iff _ i .b hk q).mp hq)
      exact black_stays D t q hqb hkq (h.lib i hF hk q hq hkq) q
        (componentD_mem_self D q .b hkq)
  · -- the q-stones of F
    intro i hF hk
    have hoff := h.off_of_kind (p := i) (by rw [hk]; decide)
    have hkD : kindAt D i = some .r := by
      rw [h.kind_off hoff] at hk
      exact hk
    rw [h' i, if_neg (by rw [hoff]; exact Bool.false_ne_true)]
    refine q_stays D t i (hA.pre.board i hF) hkD ?_
    intro q hq hkq hadj
    have hqX := h.kind_b hkq
    have hFq := hA.pre.bcl i q hF hk hq hqX hadj
    exact h.lib q hFq hqX q (componentD_mem_self _ q .b hqX) hkq
  · -- no new q-stone
    intro p hk
    rw [h' p] at hk
    by_cases hP : P p = true
    · rw [if_pos hP] at hk
      exact absurd hk (by decide)
    · rw [if_neg hP] at hk
      rw [h.kind p, if_neg hP]
      exact basicCap_kind_r D t p hk
  · -- a black stone was black or a q-stone
    intro p hk
    rw [h.kind p]
    by_cases hP : P p = true
    · rw [if_pos hP]
      exact Or.inl rfl
    · rw [if_neg hP]
      rw [h' p, if_neg hP] at hk
      exact basicCap_kind_b D t p hk
  · -- the holes keep an empty intersection
    intro e he
    rcases hA.room e he with ⟨e', he', hemp⟩
    have hoff := h.off_of_kind (p := e') (by rw [hemp]; simp)
    refine ⟨e', he', ?_⟩
    rw [h' e', if_neg (by rw [hoff]; exact Bool.false_ne_true)]
    rw [h.kind_off hoff] at hemp
    exact basicCap_kind_none D t e' hemp

theorem fix (h : Plan D F H P) (fuel t : Nat) : Plan (capFix fuel D t) F H P := by
  induction fuel generalizing D with
  | zero => exact h
  | succ f ih =>
    simp only [capFix]
    split
    · exact h
    · exact ih (h.round t)

theorem stg (h : Plan D F H P) (fuel t : Nat) : Plan (stages fuel D t) F H P := by
  induction fuel generalizing D t with
  | zero => exact h
  | succ f ih =>
    simp only [stages]
    split
    · exact h
    · split
      · exact h
      · exact ih (h.fix (n*n+1) t) (t - 1)

/-- A black stone on a point of the plan: the rest is a plan. -/
theorem place (h : Plan D F H P) (j t : Nat) (hj : P j = true) :
    Plan (D.set j (some (.b, t))) F H (fun p => P p && !(p == j)) := by
  have hjb := h.onB j hj
  have hw1 : WFD (D.set j (some (.b, t))) := by
    have hs : D.cells.size = n*n := h.wfd
    show (D.set j (some (DKind.b, t))).cells.size = n*n
    rw [set_size]
    exact hs
  have onB1 : ∀ p, (P p && !(p == j)) = true → p ∈ allIdx n := fun p hp =>
    h.onB p ((Bool.and_eq_true _ _).mp hp).1
  have hk : ∀ z, kindAt (complete D P) z
      = kindAt (complete (D.set j (some (.b, t))) (fun p => P p && !(p == j))) z := by
    intro z
    rw [h.kind z, kind_complete _ hw1 _ onB1 z]
    by_cases hz : z = j
    · rw [hz, if_pos hj, if_neg (by simp), kind_set_self D h.wfd j t .b hjb]
    · by_cases hPz : P z = true
      · rw [if_pos hPz, if_pos (by rw [hPz]; simp [hz])]
      · rw [if_neg hPz,
          if_neg (by intro hc; exact hPz ((Bool.and_eq_true _ _).mp hc).1),
          kind_set_ne D j z _ hz]
  refine ⟨hw1, onB1, ?_, alive_congr hk h.alive⟩
  intro p hp
  have ⟨hp1, hp2⟩ := (Bool.and_eq_true _ _).mp hp
  have hne : p ≠ j := by
    intro hh
    rw [hh] at hp2
    simp at hp2
  rw [kind_set_ne D j p _ hne]
  exact h.free p hp1

/-- Black plays a point of the plan and White passes: the rest of the
    plan is a plan after the turn. -/
theorem move (h : Plan D F H P) (t j : Nat) (hj : P j = true) :
    Plan (resolveTurn D t (some j) none) F H (fun p => P p && !(p == j)) := by
  unfold resolveTurn
  have hpj : placeJoint D t (some j) none = D.set j (some (.b, t)) := rfl
  rw [hpj]
  exact (h.place j t hj).stg (t+1) t

/-- With nothing left to play, F is alive. -/
theorem done (h : Plan D F H P) (hP : ∀ p, P p = false) : Alive D F H :=
  alive_congr (fun z => h.kind_off (hP z)) h.alive

end Plan

/-- Black's moves in order, White passing, from turn t on. -/
def blackRun : Display n → Nat → List Nat → Display n
  | D, _, [] => D
  | D, t, j :: js => blackRun (resolveTurn D t (some j) none) (t+1) js

/-- **Building.** Let the intersections of the list be different and
    empty, and let F be alive on the display with black stones on them.
    Black plays them in the order of the list, White passing. Then F is
    alive at the end. The order is any order. -/
theorem build {F : Nat → Bool} {H : Nat → Nat} (js : List Nat) :
    ∀ (D : Display n) (t : Nat) (P : Nat → Bool), Plan D F H P →
    (∀ p, P p = true ↔ p ∈ js) → js.Nodup → Alive (blackRun D t js) F H := by
  induction js with
  | nil =>
    intro D t P h hP _
    refine h.done (fun p => ?_)
    cases hc : P p
    · rfl
    · exact absurd ((hP p).mp hc) (List.not_mem_nil p)
  | cons j js ih =>
    intro D t P h hP hnd
    have hj : P j = true := (hP j).mpr (List.mem_cons_self j js)
    have hnd' := List.nodup_cons.mp hnd
    refine ih (resolveTurn D t (some j) none) (t+1) (fun p => P p && !(p == j))
      (h.move t j hj) ?_ hnd'.2
    intro p
    constructor
    · intro hp
      have ⟨hp1, hp2⟩ := (Bool.and_eq_true _ _).mp hp
      rcases List.mem_cons.mp ((hP p).mp hp1) with hpj | hpj
      · rw [hpj] at hp2
        simp at hp2
      · exact hpj
    · intro hp
      have hne : p ≠ j := fun hh => hnd'.1 (hh ▸ hp)
      have hp1 : P p = true := (hP p).mpr (List.mem_cons_of_mem j hp)
      show (P p && !(p == j)) = true
      rw [hp1]
      simp [hne]

theorem blackRun_swap (js : List Nat) : ∀ (D : Display n) (t : Nat),
    blackRun (swapD D) t js = swapD (whiteRun D t (js.map some)) := by
  induction js with
  | nil =>
    intro D t
    rfl
  | cons j js ih =>
    intro D t
    show blackRun (resolveTurn (swapD D) t (some j) none) (t+1) js
      = swapD (whiteRun (resolveTurn D t none (some j)) (t+1) (js.map some))
    rw [resolveTurn_swapD, ih]

/-- **Building, for White.** The same with the colors exchanged: the
    plan is read on the color-swapped display, and White plays it,
    Black passing. -/
theorem build_white {F : Nat → Bool} {H : Nat → Nat} (js : List Nat)
    (D : Display n) (t : Nat) (P : Nat → Bool) (h : Plan (swapD D) F H P)
    (hP : ∀ p, P p = true ↔ p ∈ js) (hnd : js.Nodup) :
    Alive (swapD (whiteRun D t (js.map some))) F H := by
  rw [← blackRun_swap]
  exact build js (swapD D) t P h hP hnd

/-! ### A checker

`aliveB D Fl Hl` tests the conditions for the stones Fl and the holes Hl
given as lists; `aliveB_sound` proves that it decides them soundly. -/

/-- The label of an intersection in a list of holes: 1 + the index of
    the first hole that holds it; 0 if none does. -/
def labOf : List (List Nat) → Nat → Nat
  | [], _ => 0
  | h :: hs, e => if h.contains e then 1 else
      match labOf hs e with
      | 0 => 0
      | k+1 => k+2

/-- The labelling of the board of side n by a list of holes. -/
def lab (n : Nat) (Hl : List (List Nat)) (e : Nat) : Nat :=
  if e < n*n then labOf Hl e else 0

theorem lab_board {Hl : List (List Nat)} {e : Nat} (h : lab n Hl e ≠ 0) :
    e ∈ allIdx n := by
  unfold lab at h
  by_cases he : e < n*n
  · exact mem_allIdx.mpr he
  · rw [if_neg he] at h
    exact absurd rfl h

/-- Two different members of El satisfy P. -/
def twoOf (P : Nat → Bool) (El : List Nat) : Bool :=
  El.any fun e1 => El.any fun e2 => e1 != e2 && P e1 && P e2

theorem twoOf_spec {P : Nat → Bool} {El : List Nat} (h : twoOf P El = true) :
    ∃ e1 e2, e1 ≠ e2 ∧ El.contains e1 = true ∧ El.contains e2 = true ∧
      P e1 = true ∧ P e2 = true := by
  unfold twoOf at h
  rcases List.any_eq_true.mp h with ⟨e1, h1, h'⟩
  rcases List.any_eq_true.mp h' with ⟨e2, h2, h''⟩
  have ⟨hab, hp2⟩ := (Bool.and_eq_true _ _).mp h''
  have ⟨hne, hp1⟩ := (Bool.and_eq_true _ _).mp hab
  exact ⟨e1, e2, bne_iff_ne.mp hne, List.contains_iff_mem.mpr h1,
    List.contains_iff_mem.mpr h2, hp1, hp2⟩

def aliveB (D : Display n) (Fl : List Nat) (Hl : List (List Nat)) : Bool :=
  -- the members are black stones and q-stones on the board
  Fl.all (fun i => decide (i < n*n) &&
    (kindAt D i == some .b || kindAt D i == some .r)) &&
  -- whole q-components; the black stones adjacent to the q-stones
  Fl.all (fun i => kindAt D i != some .r ||
    (allIdx n).all fun j =>
      !(adjI n j i && (kindAt D j == some .r || kindAt D j == some .b)) ||
        Fl.contains j) &&
  -- the holes: outside Fl, empty or white, closed, one empty intersection
  (allIdx n).all (fun e => lab n Hl e == 0 ||
    (!Fl.contains e && (kindAt D e == none || kindAt D e == some .w) &&
     ((allIdx n).all fun q =>
        !adjI n q e || (Fl.contains q || lab n Hl q == lab n Hl e)) &&
     ((allIdx n).any fun e' => lab n Hl e' == lab n Hl e && kindAt D e' == none))) &&
  -- two holes for every black component
  Fl.all (fun i => kindAt D i != some .b ||
    twoOf (fun a => a != 0 && ((allIdx n).any fun e => lab n Hl e == a) &&
      ((allIdx n).all fun e => lab n Hl e != a ||
        (componentD D i).any fun p => adjI n e p)) (List.range (Hl.length + 1))) &&
  -- a black stone of the set, or two holes, for every q-stone
  Fl.all (fun i => kindAt D i != some .r ||
    ((allIdx n).any fun j =>
      Fl.contains j && kindAt D j == some .b && adjI n j i) ||
    twoOf (fun a => a != 0 && ((allIdx n).any fun e => lab n Hl e == a) &&
      ((allIdx n).all fun e => lab n Hl e != a || adjI n e i))
      (List.range (Hl.length + 1)))

/-- Reading the test on a label. -/
theorem label_spec {Hl : List (List Nat)} {P : Nat → Bool} {a : Nat}
    (h : (a != 0 && ((allIdx n).any fun e => lab n Hl e == a) &&
      ((allIdx n).all fun e => lab n Hl e != a || P e)) = true) :
    a ≠ 0 ∧ (∃ e, lab n Hl e = a) ∧ ∀ e, lab n Hl e = a → P e = true := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ha : a ≠ 0 := bne_iff_ne.mp h1
  rcases List.any_eq_true.mp h2 with ⟨e, _, he⟩
  refine ⟨ha, ⟨e, beq_iff_eq.mp he⟩, ?_⟩
  intro e he
  have hb : e ∈ allIdx n := lab_board (by rw [he]; exact ha)
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h3 e hb) with hx | hx
  · exact absurd he (bne_iff_ne.mp hx)
  · exact hx

theorem imp_of_or {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  cases a <;> cases b <;> simp_all

theorem of_bne_or {x y : Option DKind} {b : Bool} (h : (x != y || b) = true)
    (hxy : x = y) : b = true := by
  rcases (Bool.or_eq_true _ _).mp h with h1 | h1
  · exact absurd hxy (bne_iff_ne.mp h1)
  · exact h1

theorem aliveB_sound {D : Display n} {Fl : List Nat} {Hl : List (List Nat)}
    (h : aliveB D Fl Hl = true) :
    Alive D (fun i => Fl.contains i) (lab n Hl) := by
  unfold aliveB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have mem : ∀ {l : List Nat} {x : Nat}, l.contains x = true → x ∈ l :=
    fun hx => List.contains_iff_mem.mp hx
  have a1 := fun i (hi : Fl.contains i = true) =>
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 i (mem hi))
  have cl : ∀ i j, Fl.contains i = true → kindAt D i = some .r → j ∈ allIdx n →
      (kindAt D j = some .r ∨ kindAt D j = some .b) → adjI n j i = true →
      Fl.contains j = true := by
    intro i j hi hk hj hkj hadj
    have x := of_bne_or (List.all_eq_true.mp h2 i (mem hi)) hk
    refine imp_of_or (List.all_eq_true.mp x j hj) ?_
    rw [hadj]
    rcases hkj with hkj | hkj <;> rw [hkj] <;> rfl
  -- the test of the holes, at an intersection with a label
  have a3 : ∀ e, lab n Hl e ≠ 0 →
      Fl.contains e = false ∧ (kindAt D e = none ∨ kindAt D e = some .w) ∧
      (∀ q, q ∈ allIdx n → adjI n q e = true →
        Fl.contains q = true ∨ lab n Hl q = lab n Hl e) ∧
      (∃ e', lab n Hl e' = lab n Hl e ∧ kindAt D e' = none) := by
    intro e hne
    have hb := lab_board hne
    rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h3 e hb) with hx | hx
    · exact absurd (beq_iff_eq.mp hx) hne
    · simp only [Bool.and_eq_true] at hx
      obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Bool.not_eq_true'] at x1
        exact x1
      · rcases (Bool.or_eq_true _ _).mp x2 with y | y
        · exact Or.inl (beq_iff_eq.mp y)
        · exact Or.inr (beq_iff_eq.mp y)
      · intro q hq hadj
        rcases (Bool.or_eq_true _ _).mp
          (imp_of_or (List.all_eq_true.mp x3 q hq) hadj) with y | y
        · exact Or.inl y
        · exact Or.inr (beq_iff_eq.mp y)
      · rcases List.any_eq_true.mp x4 with ⟨e', _, y⟩
        have ⟨y1, y2⟩ := (Bool.and_eq_true _ _).mp y
        exact ⟨e', beq_iff_eq.mp y1, beq_iff_eq.mp y2⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    exact mem_allIdx.mpr (of_decide_eq_true (a1 i hi).1)
  · intro i hi
    rcases (Bool.or_eq_true _ _).mp (a1 i hi).2 with hk | hk
    · exact Or.inl (beq_iff_eq.mp hk)
    · exact Or.inr (beq_iff_eq.mp hk)
  · intro i j hi hk hj hkj hadj
    exact cl i j hi hk hj (Or.inl hkj) hadj
  · intro i j hi hk hj hkj hadj
    exact cl i j hi hk hj (Or.inr hkj) hadj
  · intro e he
    exact lab_board he
  · intro e he
    exact (a3 e he).1
  · intro e q he hq hadj
    exact (a3 e he).2.2.1 q hq hadj
  · intro i hi hk
    have x := of_bne_or (List.all_eq_true.mp h4 i (mem hi)) hk
    rcases twoOf_spec x with ⟨a, b, hne, _, _, pa, pb⟩
    have ⟨ha, xa, ca⟩ := label_spec pa
    have ⟨hb, xb, cb⟩ := label_spec pb
    refine ⟨a, b, ha, hb, hne, xa, xb, ?_, ?_⟩
    · intro e he
      rcases List.any_eq_true.mp (ca e he) with ⟨p, hp, hadj⟩
      exact ⟨p, hp, hadj⟩
    · intro e he
      rcases List.any_eq_true.mp (cb e he) with ⟨p, hp, hadj⟩
      exact ⟨p, hp, hadj⟩
  · intro i hi hk
    rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h5 i (mem hi)) with y | y
    · have z := of_bne_or y hk
      rcases List.any_eq_true.mp z with ⟨j, hj, hj2⟩
      simp only [Bool.and_eq_true] at hj2
      exact Or.inl ⟨j, hj, hj2.1.1, beq_iff_eq.mp hj2.1.2, hj2.2⟩
    · rcases twoOf_spec y with ⟨a, b, hne, _, _, pa, pb⟩
      have ⟨ha, xa, ca⟩ := label_spec pa
      have ⟨hb, xb, cb⟩ := label_spec pb
      exact Or.inr ⟨a, b, ha, hb, hne, xa, xb, ca, cb⟩
  · intro e he
    exact (a3 e he).2.1
  · intro e he
    exact (a3 e he).2.2.2

/-! ### Examples

On the 3×3 board (index 3x + y): the four edge stones and the center,
with two opposite corners as holes; and the same shape with a q-stone in
the center, where every black stone is a component of its own and needs
two corners. On the 5×5 board (index 5x + y): a group with two holes of
two intersections each, and the same with a white stone in a hole. -/

/-- Rows from the top; B, W, q, and any other character for an empty
    intersection; every stone carries the stamp 1. -/
def ofRows (n : Nat) (rows : List String) : Display n :=
  ⟨(rows.map (fun r => r.toList.map fun c =>
      if c == 'B' then some (DKind.b, 1) else if c == 'W' then some (DKind.w, 1)
      else if c == 'q' then some (DKind.r, 1) else none)).flatten.toArray⟩

def crossB : Display 3 := ofRows 3 [".B.", "BBB", ".B."]
def crossQ : Display 3 := ofRows 3 [".B.", "BqB", ".B."]

theorem crossB_alive :
    Alive crossB (fun i => [1, 3, 4, 5, 7].contains i) (lab 3 [[0], [8]]) :=
  aliveB_sound (by decide)

theorem crossQ_alive :
    Alive crossQ (fun i => [1, 3, 4, 5, 7].contains i)
      (lab 3 [[0], [2], [6], [8]]) :=
  aliveB_sound (by decide)

/-- Two holes are needed with the q-stone: with the holes 0 and 8 only,
    the stone at 1 has one hole, and the checker refuses. -/
theorem crossQ_two_corners :
    aliveB crossQ [1, 3, 4, 5, 7] [[0], [8]] = false := by
  decide

/-- Two holes of two intersections each: {0, 1} and {10, 11}. No
    intersection of them is an eye. -/
def twoRooms : Display 5 :=
  ofRows 5 ["..BW.", "BBBW.", "..BW.", "BBBW.", "WWWW."]

theorem twoRooms_alive :
    Alive twoRooms (fun i => [2, 5, 6, 7, 12, 15, 16, 17].contains i)
      (lab 5 [[0, 1], [10, 11]]) :=
  aliveB_sound (by decide)

/-- A hole may hold white stones. -/
def twoRoomsW : Display 5 :=
  ofRows 5 ["W.BW.", "BBBW.", "..BW.", "BBBW.", "WWWW."]

theorem twoRoomsW_alive :
    Alive twoRoomsW (fun i => [2, 5, 6, 7, 12, 15, 16, 17].contains i)
      (lab 5 [[0, 1], [10, 11]]) :=
  aliveB_sound (by decide)

/-- Two black groups with one eye each (0 and 20), joined by a q-stone
    (10): a connected set of black stones and q-stones with two eyes. -/
def twoHalves : Display 5 :=
  ofRows 5 [".BW..", "BBW..", "qW...", "BBW..", ".BW.."]

/-- The checker refuses it: each black component has one eye. -/
theorem twoHalves_refused :
    aliveB twoHalves [1, 5, 6, 10, 15, 16, 21] [[0], [20]] = false := by decide

/-- And White alone takes it. White plays in the eye 20 on turn 2: the
    lower group is captured and the q-stone turns white. White plays in
    the eye 0 on turn 3: the upper group is captured. -/
theorem twoHalves_taken :
    kindAt (resolveTurn twoHalves 2 none (some 20)) 10 = some .w ∧
    kindAt (resolveTurn twoHalves 2 none (some 20)) 15 = none ∧
    kindAt (resolveTurn twoHalves 2 none (some 20)) 16 = none ∧
    kindAt (resolveTurn twoHalves 2 none (some 20)) 21 = none ∧
    kindAt (resolveTurn (resolveTurn twoHalves 2 none (some 20)) 3 none (some 0)) 1
      = none ∧
    kindAt (resolveTurn (resolveTurn twoHalves 2 none (some 20)) 3 none (some 0)) 5
      = none ∧
    kindAt (resolveTurn (resolveTurn twoHalves 2 none (some 20)) 3 none (some 0)) 6
      = none := by
  decide

/-- A group with the hole {0, 1, 5} in the corner and the eye 15. The
    corner 0 is not adjacent to the group. -/
def bentThree : Display 5 :=
  ofRows 5 ["..BW.", ".BBW.", "BBWW.", ".BW..", "BBW.."]

/-- The checker refuses it. -/
theorem bentThree_refused :
    aliveB bentThree [2, 6, 7, 10, 11, 16, 20, 21] [[0, 1, 5], [15]] = false := by
  decide

/-- And White alone takes it: 1 and 5 keep the liberty 0, then 15. -/
theorem bentThree_taken :
    kindAt (resolveTurn (resolveTurn (resolveTurn bentThree 2 none (some 1))
      3 none (some 5)) 4 none (some 15)) 2 = none ∧
    kindAt (resolveTurn (resolveTurn (resolveTurn bentThree 2 none (some 1))
      3 none (some 5)) 4 none (some 15)) 10 = none ∧
    kindAt (resolveTurn (resolveTurn (resolveTurn bentThree 2 none (some 1))
      3 none (some 5)) 4 none (some 15)) 21 = none := by
  decide

end SgoLife
