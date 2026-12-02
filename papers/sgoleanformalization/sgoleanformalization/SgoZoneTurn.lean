/- SgoZoneTurn.lean — a turn of one player, seen from a clean zone.

   Part of the clean-zone proof of the checkmate count (PLAN_MATEZ.md,
   step 2). Z is a set of intersections. Z is *clean* on a display when
   it holds no q-stone and every chain meeting it has a liberty. The
   rest of the board may hold anything: q-stones, standoffs.

   Part A (this file, first half): a clean zone is fixed by the
   resolution. `basicCap_clean`: one round of the capture reduction
   leaves every point of a clean zone as it is, and the zone stays clean
   (a capture needs a chain without liberty; nothing fills an empty
   point; a chain with a liberty keeps its stones). `capFix_clean`,
   `stages_clean`: so do the capture fixpoint and the stages, whatever
   happens elsewhere on the board.
-/
import SgoLife
import SgoStage1

open SgoGo SgoDisplay SgoInv SgoLife

namespace SgoZone

variable {n : Nat}

/-- Z is clean on X: no q-stone in Z, and every chain meeting Z has a liberty. -/
def CleanZ (X : Display n) (Z : Nat → Prop) : Prop :=
  ∀ x, Z x → kindAt X x ≠ some .r ∧ (occD X x = true → noLibD X (componentD X x) = false)

theorem occ_of_get {X Y : Display n} {x : Nat} (h : X.get x = Y.get x) :
    occD X x = occD Y x := by
  unfold occD; rw [h]

theorem kind_none_of_occ_false {X : Display n} {x : Nat} (h : occD X x = false) :
    kindAt X x = none := by
  unfold occD at h; unfold kindAt
  cases hg : X.get x with
  | none => rfl
  | some c => rw [hg] at h; exact absurd h (by simp)

/-- A stone whose chain has a liberty is in no captured set. -/
theorem not_captured_of_lib {X : Display n} {x : Nat} {k : DKind}
    (_hxk : kindAt X x = some k) (hlib : noLibD X (componentD X x) = false)
    (t : Nat) (k' : DKind) : x ∉ capturedOf X t k' := by
  intro hm
  rcases (mem_capturedOf X t k' x).mp hm with ⟨p, hpb, hpk, hcap, hxp⟩
  have hnl := noLibD_of_isCaptured hcap
  have hsame := componentD_eq_mem X p x k' hpb hpk hxp
  rw [← noLibD_congr X _ _ hsame, hlib] at hnl
  exact Bool.noConfusion hnl

/-- A stone whose chain has a liberty and is no q-stone: its chain keeps
    its stones through a round. -/
theorem chain_stays (X : Display n) (t x : Nat) (hxb : x ∈ allIdx n) {k : DKind}
    (hxk : kindAt X x = some k) (hkr : k ≠ .r)
    (hlib : noLibD X (componentD X x) = false) (q : Nat)
    (hq : q ∈ componentD X x) : (basicCap X t).get q = X.get q := by
  have hqk : kindAt X q = some k := componentD_kind X x k hxk q hq
  have hqb : q ∈ allIdx n :=
    ConnK_board hxb ((componentD_mem_iff X x k hxk q).mp hq)
  have hlibq : noLibD X (componentD X q) = false := by
    rw [noLibD_congr X (componentD X q) (componentD X x)
      (componentD_eq_mem X x q k hxb hxk hq)]
    exact hlib
  exact basicCap_keep X t q (mem_allIdx.mp hqb)
    (not_captured_of_lib hqk hlibq t .b) (not_captured_of_lib hqk hlibq t .w)
    (by rw [hqk]; intro h; exact hkr (Option.some.inj h))

/-- **One round.** A clean zone is fixed point by point, and stays clean. -/
theorem basicCap_clean {X : Display n} {Z : Nat → Prop}
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hc : CleanZ X Z) (t : Nat) :
    (∀ x, Z x → (basicCap X t).get x = X.get x) ∧ CleanZ (basicCap X t) Z := by
  -- a point of Z: a stone of it keeps its chain; an empty point stays empty
  have hfix : ∀ x, Z x → (basicCap X t).get x = X.get x := by
    intro x hx
    cases hk : kindAt X x with
    | none =>
      have h1 := basicCap_kind_none X t x hk
      rw [get_none_of_kind h1, get_none_of_kind hk]
    | some k =>
      have hkr : k ≠ .r := fun h => (hc x hx).1 (by rw [hk, h])
      exact chain_stays X t x (hZb x hx) hk hkr ((hc x hx).2 (occD_of_kind hk)) x
        (componentD_mem_self X x k hk)
  refine ⟨hfix, ?_⟩
  intro x hx
  have hgx := hfix x hx
  have hkx : kindAt (basicCap X t) x = kindAt X x := kind_of_get hgx
  refine ⟨by rw [hkx]; exact (hc x hx).1, ?_⟩
  intro hocc
  have hocc0 : occD X x = true := by
    rw [← occ_of_get hgx]; exact hocc
  cases hk : kindAt X x with
  | none => exact absurd hocc0 (by rw [occ_false_of_kind hk]; simp)
  | some k =>
    have hkr : k ≠ .r := fun h => (hc x hx).1 (by rw [hk, h])
    have hlib := (hc x hx).2 hocc0
    -- the liberty stays empty and the chain keeps its stones
    rcases (noLibD_eq_false_iff X _).mp hlib with ⟨q, hqb, hqe, w, hw, hadj⟩
    have hqk : kindAt X q = none := kind_none_of_occ_false hqe
    have hqe' : occD (basicCap X t) q = false :=
      occ_false_of_kind (basicCap_kind_none X t q hqk)
    have hxb := hZb x hx
    have hk' : kindAt (basicCap X t) x = some k := by rw [hkx, hk]
    have hsub : ∀ m, m ∈ componentD X x → m ∈ componentD (basicCap X t) x :=
      componentD_transport_rel X (basicCap X t) k x hk (fun m hm => by
        rw [kind_of_get (chain_stays X t x hxb hk hkr hlib m hm)]
        exact componentD_kind X x k hk m hm)
    exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe', w, hsub w hw, hadj⟩

/-- The capture fixpoint fixes a clean zone, and keeps it clean. -/
theorem capFix_clean (fuel : Nat) {X : Display n} {Z : Nat → Prop}
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hc : CleanZ X Z) (t : Nat) :
    (∀ x, Z x → (capFix fuel X t).get x = X.get x) ∧ CleanZ (capFix fuel X t) Z := by
  induction fuel generalizing X with
  | zero => exact ⟨fun _ _ => rfl, hc⟩
  | succ f ih =>
    simp only [capFix]
    split
    · exact ⟨fun _ _ => rfl, hc⟩
    · have h1 := basicCap_clean hZb hc t
      have h2 := ih h1.2
      exact ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), h2.2⟩

/-- The stages fix a clean zone, and keep it clean. -/
theorem stages_clean (fuel : Nat) {X : Display n} {Z : Nat → Prop}
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hc : CleanZ X Z) (t : Nat) :
    (∀ x, Z x → (stages fuel X t).get x = X.get x) ∧ CleanZ (stages fuel X t) Z := by
  induction fuel generalizing X t with
  | zero => exact ⟨fun _ _ => rfl, hc⟩
  | succ f ih =>
    simp only [stages]
    split
    · exact ⟨fun _ _ => rfl, hc⟩
    · have h1 := capFix_clean (n*n+1) hZb hc t
      split
      · exact ⟨fun _ _ => rfl, hc⟩
      · have h2 := ih h1.2 (t - 1)
        exact ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), h2.2⟩

/-! ### Part B: a move outside the zone, or a pass -/

/-- A stone placed outside a clean zone leaves the zone as it is and clean, when every chain
    meeting the zone has a liberty other than the placed point. -/
theorem placed_outside {E : Display n} {Z : Nat → Prop} (hc : CleanZ E Z)
    (t : Nat) (c : DKind) {j : Nat} (hj : ¬ Z j) (hje : kindAt E j = none)
    (hlib : ∀ x, Z x → occD E x = true → ∃ q, q ≠ j ∧ q ∈ allIdx n ∧ occD E q = false ∧
        ∃ r, r ∈ componentD E x ∧ adjI n q r = true) :
    (∀ x, Z x → (placedT E t c j).get x = E.get x) ∧ CleanZ (placedT E t c j) Z := by
  have hne : ∀ x, Z x → x ≠ j := fun x hx h => hj (h ▸ hx)
  have hget : ∀ x, Z x → (placedT E t c j).get x = E.get x := fun x hx =>
    pT_get_ne E t c j x (hne x hx)
  refine ⟨hget, ?_⟩
  intro x hx
  have hkx : kindAt (placedT E t c j) x = kindAt E x := pT_kind_ne E t c j x (hne x hx)
  refine ⟨by rw [hkx]; exact (hc x hx).1, ?_⟩
  intro hocc
  have hocc0 : occD E x = true := by rw [← pT_occ_ne E t c j x (hne x hx)]; exact hocc
  rcases hlib x hx hocc0 with ⟨q, hqj, hqb, hqe, r, hr, hadj⟩
  cases hk : kindAt E x with
  | none => exact absurd hocc0 (by rw [occ_false_of_kind hk]; simp)
  | some k =>
    have hsub : ∀ m, m ∈ componentD E x → m ∈ componentD (placedT E t c j) x :=
      componentD_transport_rel E (placedT E t c j) k x hk (fun m hm => by
        have hmk := componentD_kind E x k hk m hm
        have hmj : m ≠ j := by
          intro h; rw [h, hje] at hmk; exact absurd hmk (by simp)
        rw [pT_kind_ne E t c j m hmj]; exact hmk)
    have hqe' : occD (placedT E t c j) q = false := by rw [pT_occ_ne E t c j q hqj]; exact hqe
    exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe', r, hsub r hr, hadj⟩

/-- A pass: the zone stays as it is, and clean. -/
theorem resolve_pass {E : Display n} {Z : Nat → Prop}
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hc : CleanZ E Z) (t : Nat) :
    (∀ x, Z x → (resolveTurn E t none none).get x = E.get x) ∧
      CleanZ (resolveTurn E t none none) Z :=
  stages_clean (t+1) hZb hc t

/-- Black moves outside a clean zone: the zone stays as it is, and clean. -/
theorem resolve_outside_b {E : Display n} {Z : Nat → Prop}
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hc : CleanZ E Z) (t : Nat)
    {j : Nat} (hj : ¬ Z j) (hje : kindAt E j = none)
    (hlib : ∀ x, Z x → occD E x = true → ∃ q, q ≠ j ∧ q ∈ allIdx n ∧ occD E q = false ∧
        ∃ r, r ∈ componentD E x ∧ adjI n q r = true) :
    (∀ x, Z x → (resolveTurn E t (some j) none).get x = E.get x) ∧
      CleanZ (resolveTurn E t (some j) none) Z := by
  have h1 := placed_outside hc t .b hj hje hlib
  have h2 := stages_clean (t+1) hZb h1.2 t
  exact ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), h2.2⟩

/-- White moves outside a clean zone: the zone stays as it is, and clean. -/
theorem resolve_outside_w {E : Display n} {Z : Nat → Prop}
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hc : CleanZ E Z) (t : Nat)
    {j : Nat} (hj : ¬ Z j) (hje : kindAt E j = none)
    (hlib : ∀ x, Z x → occD E x = true → ∃ q, q ≠ j ∧ q ∈ allIdx n ∧ occD E q = false ∧
        ∃ r, r ∈ componentD E x ∧ adjI n q r = true) :
    (∀ x, Z x → (resolveTurn E t none (some j)).get x = E.get x) ∧
      CleanZ (resolveTurn E t none (some j)) Z := by
  have h1 := placed_outside hc t .w hj hje hlib
  have h2 := stages_clean (t+1) hZb h1.2 t
  exact ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), h2.2⟩

/-! ### Part C: a move inside the zone -/

/-- The setting of a move by c at the empty point i of a clean zone Z of E. The zone is sealed:
    a neighbor of Z outside Z is a black or white stone whose chain has a liberty outside Z. -/
structure ZoneMove (E : Display n) (Z : Nat → Prop) (t : Nat) (c : DKind) (i : Nat) : Prop where
  wf : WFD E
  ht : 1 ≤ t
  st : StampsBelow E t
  zb : ∀ x, Z x → x ∈ allIdx n
  clean : CleanZ E Z
  wall : ∀ u v, Z u → v ∈ allIdx n → adjI n v u = true → ¬ Z v →
    (kindAt E v = some .b ∨ kindAt E v = some .w) ∧
    ∃ q, ¬ Z q ∧ q ∈ allIdx n ∧ occD E q = false ∧ ∃ r, r ∈ componentD E v ∧ adjI n q r = true
  cr : c ≠ .r
  iz : Z i
  ie : kindAt E i = none

section
variable {E : Display n} {Z : Nat → Prop} {t : Nat} {c : DKind} {i : Nat}

theorem ZoneMove.ilt (h : ZoneMove E Z t c i) : i < n*n := mem_allIdx.mp (h.zb i h.iz)

/-- A chain of E grows into the chain of the placed display. -/
theorem ZoneMove.grow (h : ZoneMove E Z t c i) {x : Nat} {k : DKind} (hk : kindAt E x = some k) :
    ∀ m, m ∈ componentD E x → m ∈ componentD (placedT E t c i) x :=
  componentD_transport_rel E (placedT E t c i) k x hk (fun m hm => by
    have hmk := componentD_kind E x k hk m hm
    have hmi : m ≠ i := by intro h'; rw [h', h.ie] at hmk; exact absurd hmk (by simp)
    rw [pT_kind_ne E t c i m hmi]; exact hmk)

/-- A chain of the placed display through a wall stone has a liberty. -/
theorem ZoneMove.wall_lib (h : ZoneMove E Z t c i) {u v : Nat} (hu : Z u) (hvb : v ∈ allIdx n)
    (hadj : adjI n v u = true) (hv : ¬ Z v) :
    noLibD (placedT E t c i) (componentD (placedT E t c i) v) = false := by
  rcases h.wall u v hu hvb hadj hv with ⟨hk, q, hqZ, hqb, hqe, r, hr, hqr⟩
  have hqi : q ≠ i := fun e => hqZ (e ▸ h.iz)
  have hqe' : occD (placedT E t c i) q = false := by rw [pT_occ_ne E t c i q hqi]; exact hqe
  rcases hk with hk | hk
  · exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe', r, h.grow hk r hr, hqr⟩
  · exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe', r, h.grow hk r hr, hqr⟩

/-- A chain of the placed display meeting Z without a liberty lies in Z. -/
theorem ZoneMove.trapped_in (h : ZoneMove E Z t c i) {x : Nat} {k : DKind} (hx : Z x)
    (hk : kindAt (placedT E t c i) x = some k)
    (hnl : noLibD (placedT E t c i) (componentD (placedT E t c i) x) = true) :
    ∀ y, y ∈ componentD (placedT E t c i) x → Z y := by
  intro y hy
  have hconn := (componentD_mem_iff _ x k hk y).mp hy
  clear hy
  induction hconn with
  | refl => exact hx
  | @step j q hc' hqb hqk hadj ih =>
    by_cases hq : Z q
    · exact hq
    · exfalso
      have hlib := h.wall_lib ih hqb hadj hq
      have hqm : q ∈ componentD (placedT E t c i) x :=
        (componentD_mem_iff _ x k hk q).mpr (ConnK.step hc' hqb hqk hadj)
      rw [noLibD_congr _ _ _ (componentD_eq_mem _ x q k (h.zb x hx) hk hqm), hnl] at hlib
      exact Bool.noConfusion hlib

/-- No q-stone next to a stone of Z on the placed display. -/
theorem ZoneMove.no_red (h : ZoneMove E Z t c i) {y z : Nat} (hy : Z y) (hzb : z ∈ allIdx n)
    (hadj : adjI n z y = true) : kindAt (placedT E t c i) z ≠ some .r := by
  by_cases hzi : z = i
  · subst hzi; rw [pT_kind_self E t c z h.wf h.ilt]; intro e; exact h.cr (Option.some.inj e)
  · rw [pT_kind_ne E t c i z hzi]
    by_cases hz : Z z
    · exact (h.clean z hz).1
    · rcases (h.wall y z hy hzb hadj hz).1 with hk | hk <;> rw [hk] <;> decide

theorem opp_ne (hc : c ≠ .r) : c.opp ≠ c := by
  cases c <;> simp [DKind.opp] at hc ⊢

theorem ZoneMove.ikind (h : ZoneMove E Z t c i) : kindAt (placedT E t c i) i = some c :=
  pT_kind_self E t c i h.wf h.ilt

/-- An opposing chain of Z left without a liberty is trapped on this turn: its last liberty was i. -/
theorem ZoneMove.opp_trapped (h : ZoneMove E Z t c i) {x : Nat} (hx : Z x)
    (hk : kindAt (placedT E t c i) x = some c.opp)
    (hnl : noLibD (placedT E t c i) (componentD (placedT E t c i) x) = true) :
    trappedOnTurn (placedT E t c i) (componentD (placedT E t c i) x) t = true := by
  have hxi : x ≠ i := by intro e; rw [e, h.ikind] at hk; exact opp_ne h.cr (Option.some.inj hk).symm
  have hkE : kindAt E x = some c.opp := by rw [← pT_kind_ne E t c i x hxi]; exact hk
  rcases (noLibD_eq_false_iff E _).mp ((h.clean x hx).2 (occD_of_kind hkE))
    with ⟨q, hqb, hqe, r, hr, hqr⟩
  have hrP := h.grow hkE r hr
  by_cases hqi : q = i
  · subst hqi
    have hinot : q ∉ componentD (placedT E t c q) x := by
      intro hm
      have := componentD_kind _ x c.opp hk q hm
      rw [h.ikind] at this; exact opp_ne h.cr (Option.some.inj this).symm
    exact trapped_on_t _ t (pT_stamp_le E t c q h.wf h.ilt h.st) _ hnl q h.ilt
      (pT_occ_self E t c q h.wf h.ilt) (pT_stamp_self E t c q h.wf h.ilt) hinot
      (List.any_eq_true.mpr ⟨r, hrP, hqr⟩)
  · exfalso
    have hqe' : occD (placedT E t c i) q = false := by rw [pT_occ_ne E t c i q hqi]; exact hqe
    have hlib := (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe', r, hrP, hqr⟩
    rw [hnl] at hlib; exact Bool.noConfusion hlib

/-- A chain of the mover in Z other than the chain of i keeps a liberty. -/
theorem ZoneMove.own_lib (h : ZoneMove E Z t c i) {x : Nat} (hx : Z x)
    (hk : kindAt (placedT E t c i) x = some c)
    (hxi : x ∉ componentD (placedT E t c i) i) :
    noLibD (placedT E t c i) (componentD (placedT E t c i) x) = false := by
  have hii : i ∈ componentD (placedT E t c i) i := componentD_mem_self _ i c h.ikind
  have hne : x ≠ i := by intro e; rw [e] at hxi; exact hxi hii
  have hkE : kindAt E x = some c := by rw [← pT_kind_ne E t c i x hne]; exact hk
  rcases (noLibD_eq_false_iff E _).mp ((h.clean x hx).2 (occD_of_kind hkE))
    with ⟨q, hqb, hqe, r, hr, hqr⟩
  have hrP := h.grow hkE r hr
  by_cases hqi : q = i
  · exfalso
    subst hqi
    have hiX : q ∈ componentD (placedT E t c q) x :=
      componentD_maximal _ x c hk q hqb h.ikind r hrP hqr
    have hsame := componentD_eq_mem _ x q c (h.zb x hx) hk hiX
    exact hxi ((hsame x).mpr (componentD_mem_self _ x c hk))
  · have hqe' : occD (placedT E t c i) q = false := by rw [pT_occ_ne E t c i q hqi]; exact hqe
    exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe', r, hrP, hqr⟩

/-- No q-stone is next to a chain lying in Z: Condition 2 holds. -/
theorem ZoneMove.cond2 (h : ZoneMove E Z t c i) {T : List Nat} (hT : ∀ y, y ∈ T → Z y) (k : DKind) :
    capCond2 (placedT E t c i) T k = true := by
  unfold capCond2
  apply List.all_eq_true.mpr
  intro r hr
  exfalso
  have ⟨hrb, hpr⟩ := List.mem_filter.mp hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hpr
  rcases List.any_eq_true.mp hpr.2 with ⟨y, hy, hadj⟩
  exact h.no_red (hT y hy) hrb hadj hpr.1

/-- **An opposing chain of Z left without a liberty is captured** (Condition 5, the suicidal
    capture: every chain next to it trapped on this turn holds the new stone). -/
theorem ZoneMove.opp_captured (h : ZoneMove E Z t c i) {x : Nat} (hx : Z x)
    (hk : kindAt (placedT E t c i) x = some c.opp)
    (hnl : noLibD (placedT E t c i) (componentD (placedT E t c i) x) = true) :
    isCaptured (placedT E t c i) (componentD (placedT E t c i) x) c.opp t = true := by
  have hin := h.trapped_in hx hk hnl
  have htr := h.opp_trapped hx hk hnl
  have c5 : capCond5 (placedT E t c i) (componentD (placedT E t c i) x) t = true := by
    unfold capCond5
    simp only [Bool.and_eq_true]
    refine ⟨htr, ?_, ?_⟩
    · apply List.all_eq_true.mpr
      intro y hy
      have hyk := componentD_kind _ x c.opp hk y hy
      have hyi : y ≠ i := by intro e; rw [e, h.ikind] at hyk; exact opp_ne h.cr (Option.some.inj hyk).symm
      have := pT_stamp_old E t c i h.st y hyi
      simp only [bne_iff_ne, ne_eq]; omega
    · apply List.all_eq_true.mpr
      intro z hz
      have ⟨hzb, hzp⟩ := List.mem_filter.mp hz
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzp
      cases htz : trappedOnTurn (placedT E t c i) (componentD (placedT E t c i) z) t with
      | false => rfl
      | true =>
        simp only [Bool.true_and, Bool.not_not]
        rcases List.any_eq_true.mp hzp.2 with ⟨y, hy, hadj⟩
        cases hzk : kindAt (placedT E t c i) z with
        | none => rw [occ_false_of_kind hzk] at hzp; exact absurd hzp.1.1 (by simp)
        | some k =>
          have hkr : k ≠ .r := fun e => h.no_red (hin y hy) hzb hadj (by rw [hzk, e])
          rcases kind_c_or_opp c k h.cr hkr with hkc | hko
          · rw [hkc] at hzk
            by_cases hiz : i ∈ componentD (placedT E t c i) z
            · exact List.any_eq_true.mpr ⟨i, hiz, by
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
                refine ⟨pT_stamp_self E t c i h.wf h.ilt, ?_⟩
                rw [h.ikind]; intro e; exact h.cr (Option.some.inj e)⟩
            · rw [own_color_comp_not_trapped t h.ht E c i h.wf h.ilt h.st z hzk hiz] at htz
              exact absurd htz (by simp)
          · rw [hko] at hzk
            have := componentD_maximal _ x c.opp hk z hzb hzk y hy hadj
            rw [List.contains_iff_mem.mpr this] at hzp
            exact absurd hzp.1.2 (by simp)
  rw [isCaptured_eq_print]
  unfold isCapturedPrint capCond1
  rw [hnl, h.cond2 hin, c5]
  simp

theorem stoneTrapped_defender (D : Display n) (z : Nat) (attacker : DKind) (ha : attacker ≠ .r)
    (hk : kindAt D z = some attacker.opp) :
    stoneTrapped D z attacker = noLibD D (componentD D z) := by
  cases attacker with
  | b => simp [stoneTrapped, hk, DKind.opp]
  | w => simp [stoneTrapped, hk, DKind.opp]
  | r => exact absurd rfl ha

/-- An opposing chain next to the chain of i, left without a liberty: the move captures it. -/
def DeadAdj (P : Display n) (c : DKind) (i : Nat) : Prop :=
  ∃ z, z ∈ allIdx n ∧ kindAt P z = some c.opp ∧ noLibD P (componentD P z) = true ∧
    ∃ y, y ∈ componentD P i ∧ adjI n z y = true

/-- A stone of the placed display is at a stamp at most t. -/
theorem ZoneMove.stamp_le (h : ZoneMove E Z t c i) :
    ∀ z, occD (placedT E t c i) z = true → stampAt (placedT E t c i) z ≤ t :=
  fun z _ => pT_stamp_le E t c i h.wf h.ilt h.st z

/-- **A suicide.** The chain of i, without a liberty and capturing nothing, is captured. -/
theorem ZoneMove.own_captured (h : ZoneMove E Z t c i)
    (hnl : noLibD (placedT E t c i) (componentD (placedT E t c i) i) = true)
    (hnd : ¬ DeadAdj (placedT E t c i) c i) :
    isCaptured (placedT E t c i) (componentD (placedT E t c i) i) c t = true := by
  have hin := h.trapped_in h.iz h.ikind hnl
  have htr : trappedOnTurn (placedT E t c i) (componentD (placedT E t c i) i) t = true :=
    trappedOnTurn_of_member _ _ t hnl h.stamp_le
      (fun z hz => occD_of_kind (componentD_kind _ i c h.ikind z hz))
      i (componentD_mem_self _ i c h.ikind) (pT_stamp_self E t c i h.wf h.ilt)
  have c3 : capCond3 (placedT E t c i) (componentD (placedT E t c i) i) c t = true := by
    unfold capCond3 adjStonesOf
    simp only [Bool.and_eq_true]
    refine ⟨htr, ?_⟩
    apply List.all_eq_true.mpr
    intro z hz
    have ⟨hzb, hzp⟩ := List.mem_filter.mp hz
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzp
    rcases List.any_eq_true.mp hzp.2 with ⟨y, hy, hadj⟩
    cases hzk : kindAt (placedT E t c i) z with
    | none => rw [occ_false_of_kind hzk] at hzp; exact absurd hzp.1.1 (by simp)
    | some k =>
      have hkr : k ≠ .r := fun e => h.no_red (hin y hy) hzb hadj (by rw [hzk, e])
      rcases kind_c_or_opp c k h.cr hkr with hkc | hko
      · have h1 : (some k == some c.opp) = false := by
          rw [hkc, beq_eq_false_iff_ne]; intro e; exact opp_ne h.cr (Option.some.inj e).symm
        have h2 : (some k == some DKind.r) = false := by
          rw [beq_eq_false_iff_ne]; intro e; exact hkr (Option.some.inj e)
        rw [h1, h2]; rfl
      · have hzk' : kindAt (placedT E t c i) z = some c.opp := by rw [hzk, hko]
        rw [stoneTrappedBy_defender _ z c t h.cr hzk']
        cases htz : trappedOnTurn (placedT E t c i) (componentD (placedT E t c i) z) t with
        | false => simp
        | true =>
          exfalso; apply hnd
          refine ⟨z, hzb, hzk', ?_, y, hy, hadj⟩
          unfold trappedOnTurn at htz
          exact (Bool.and_eq_true _ _).mp htz |>.1
  rw [isCaptured_eq_print]
  unfold isCapturedPrint capCond1
  rw [hnl, h.cond2 hin, c3]
  simp

/-- **A capture.** When the move captures an opposing chain next to it, the chain of i stays. -/
theorem ZoneMove.own_not_captured (h : ZoneMove E Z t c i)
    (hd : DeadAdj (placedT E t c i) c i) :
    isCaptured (placedT E t c i) (componentD (placedT E t c i) i) c t = false := by
  rw [isCaptured_eq_print]
  unfold isCapturedPrint capCond1
  cases hnl : noLibD (placedT E t c i) (componentD (placedT E t c i) i) with
  | false => simp
  | true =>
    have hin := h.trapped_in h.iz h.ikind hnl
    rcases hd with ⟨z, hzb, hzk, hznl, y, hy, hadj⟩
    have hzZ : Z z := by
      by_cases hz : Z z
      · exact hz
      · have := h.wall_lib (hin y hy) hzb hadj hz
        rw [hznl] at this; exact absurd this (by simp)
    have hzn : z ∉ componentD (placedT E t c i) i := by
      intro hm
      have := componentD_kind _ i c h.ikind z hm
      rw [hzk] at this; exact opp_ne h.cr (Option.some.inj this)
    have hzadj : z ∈ adjStonesOf (placedT E t c i) (componentD (placedT E t c i) i) := by
      unfold adjStonesOf
      apply List.mem_filter.mpr
      refine ⟨hzb, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨occD_of_kind hzk, ?_⟩, List.any_eq_true.mpr ⟨y, hy, hadj⟩⟩
      cases hcz : (componentD (placedT E t c i) i).contains z with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hcz) hzn
    have hzo : (kindAt (placedT E t c i) z == some c.opp || kindAt (placedT E t c i) z == some .r)
        = true := by rw [hzk]; simp
    have c3 : capCond3 (placedT E t c i) (componentD (placedT E t c i) i) c t = false := by
      unfold capCond3
      have hall : ((adjStonesOf (placedT E t c i) (componentD (placedT E t c i) i)).all fun z =>
          !((kindAt (placedT E t c i) z == some c.opp || kindAt (placedT E t c i) z == some .r) &&
            stoneTrappedBy (placedT E t c i) z c t)) = false := by
        cases hA : ((adjStonesOf (placedT E t c i) (componentD (placedT E t c i) i)).all fun z =>
            !((kindAt (placedT E t c i) z == some c.opp || kindAt (placedT E t c i) z == some .r) &&
              stoneTrappedBy (placedT E t c i) z c t)) with
        | false => rfl
        | true =>
          have := List.all_eq_true.mp hA z hzadj
          rw [hzo, stoneTrappedBy_defender _ z c t h.cr hzk, h.opp_trapped hzZ hzk hznl] at this
          exact absurd this (by simp)
      rw [hall]; simp
    have c4 : capCond4 (placedT E t c i) (componentD (placedT E t c i) i) c = false := by
      unfold capCond4
      cases hA : ((adjStonesOf (placedT E t c i) (componentD (placedT E t c i) i)).all fun z =>
          !((kindAt (placedT E t c i) z == some c.opp || kindAt (placedT E t c i) z == some .r) &&
            stoneTrapped (placedT E t c i) z c)) with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp hA z hzadj
        rw [hzo, stoneTrapped_defender _ z c h.cr hzk, hznl] at this
        exact absurd this (by simp)
    have c5 : capCond5 (placedT E t c i) (componentD (placedT E t c i) i) t = false := by
      unfold capCond5
      have hall : (componentD (placedT E t c i) i).all (fun q => stampAt (placedT E t c i) q != t)
          = false := by
        cases hA : (componentD (placedT E t c i) i).all (fun q => stampAt (placedT E t c i) q != t) with
        | false => rfl
        | true =>
          have := List.all_eq_true.mp hA i (componentD_mem_self _ i c h.ikind)
          rw [pT_stamp_self E t c i h.wf h.ilt] at this
          exact absurd this (by simp)
      rw [hall]; simp
    rw [c3, c4, c5]; simp

/-- Membership in a captured set, read at the stone's own chain. -/
theorem mem_capturedOf_self (D : Display n) (t : Nat) (k : DKind) {x : Nat} (hxb : x ∈ allIdx n) :
    x ∈ capturedOf D t k ↔ kindAt D x = some k ∧ isCaptured D (componentD D x) k t = true := by
  constructor
  · intro hm
    rcases (mem_capturedOf D t k x).mp hm with ⟨p, hpb, hpk, hcap, hxp⟩
    refine ⟨componentD_kind D p k hpk x hxp, ?_⟩
    rw [isCaptured_congr D _ _ k t (componentD_eq_mem D p x k hpb hpk hxp)]
    exact hcap
  · rintro ⟨hk, hcap⟩
    exact (mem_capturedOf D t k x).mpr ⟨x, hxb, hk, hcap, componentD_mem_self D x k hk⟩

/-- What the first round removes from Z. -/
def Removed (P : Display n) (c : DKind) (i x : Nat) : Prop :=
  (kindAt P x = some c.opp ∧ noLibD P (componentD P x) = true) ∨
  (x ∈ componentD P i ∧ noLibD P (componentD P i) = true ∧ ¬ DeadAdj P c i)

/-- A stone of Z in a captured chain is Removed. -/
theorem ZoneMove.removed_of_cap (h : ZoneMove E Z t c i) {x : Nat} (hx : Z x) {k : DKind}
    (hkr : k ≠ .r) (hk : kindAt (placedT E t c i) x = some k)
    (hcap : isCaptured (placedT E t c i) (componentD (placedT E t c i) x) k t = true) :
    Removed (placedT E t c i) c i x := by
  have hnl := noLibD_of_isCaptured hcap
  rcases kind_c_or_opp c k h.cr hkr with hkc | hko
  · right
    rw [hkc] at hk hcap
    by_cases hxi : x ∈ componentD (placedT E t c i) i
    · have hsame := componentD_eq_mem _ i x c (h.zb i h.iz) h.ikind hxi
      refine ⟨hxi, by rw [← noLibD_congr _ _ _ hsame]; exact hnl, ?_⟩
      intro hd
      have h1 := h.own_not_captured hd
      rw [← isCaptured_congr _ _ _ c t hsame, hcap] at h1
      exact absurd h1 (by simp)
    · rw [h.own_lib hx hk hxi] at hnl; exact absurd hnl (by simp)
  · left; exact ⟨by rw [hk, hko], hnl⟩

/-- **The first round on Z**: exactly the removed stones go; the rest of Z is as placed. -/
theorem ZoneMove.round_get (h : ZoneMove E Z t c i) {x : Nat} (hx : Z x) :
    (basicCap (placedT E t c i) t).get x =
      (open Classical in if Removed (placedT E t c i) c i x then none else (placedT E t c i).get x) := by
  have hxb := h.zb x hx
  have hxlt := mem_allIdx.mp hxb
  -- x is in a captured set exactly when Removed
  have hiff : (x ∈ capturedOf (placedT E t c i) t .b ∨ x ∈ capturedOf (placedT E t c i) t .w) ↔
      Removed (placedT E t c i) c i x := by
    rw [mem_capturedOf_self _ t .b hxb, mem_capturedOf_self _ t .w hxb]
    constructor
    · rintro (⟨hk, hcap⟩ | ⟨hk, hcap⟩)
      · exact h.removed_of_cap hx (by decide) hk hcap
      · exact h.removed_of_cap hx (by decide) hk hcap
    · rintro (⟨hk, hnl⟩ | ⟨hxi, hnl, hnd⟩)
      · have hcap := h.opp_captured hx hk hnl
        cases hc : c with
        | b => right; rw [hc] at hk hcap; exact ⟨hk, hcap⟩
        | w => left; rw [hc] at hk hcap; exact ⟨hk, hcap⟩
        | r => exact absurd hc h.cr
      · have hk : kindAt (placedT E t c i) x = some c := componentD_kind _ i c h.ikind x hxi
        have hsame := componentD_eq_mem _ i x c (h.zb i h.iz) h.ikind hxi
        have hcap := h.own_captured hnl hnd
        rw [← isCaptured_congr _ _ _ c t hsame] at hcap
        cases hc : c with
        | b => left; rw [hc] at hk hcap; exact ⟨hk, hcap⟩
        | w => right; rw [hc] at hk hcap; exact ⟨hk, hcap⟩
        | r => exact absurd hc h.cr
  rw [basicCap_get' _ t x hxlt]
  have hnr : kindAt (placedT E t c i) x ≠ some .r := by
    by_cases hxi : x = i
    · rw [hxi, h.ikind]; intro e; exact h.cr (Option.some.inj e)
    · rw [pT_kind_ne E t c i x hxi]; exact (h.clean x hx).1
  have hr1 : (kindAt (placedT E t c i) x == some DKind.r) = false := by
    rw [beq_eq_false_iff_ne]; exact hnr
  rw [hr1]
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  by_cases hR : Removed (placedT E t c i) c i x
  · have hm := hiff.mpr hR
    have hc : (capturedOf (placedT E t c i) t .b ++ capturedOf (placedT E t c i) t .w).contains x
        = true := List.contains_iff_mem.mpr (List.mem_append.mpr hm)
    rw [hc]; simp [hR]
  · have hc : (capturedOf (placedT E t c i) t .b ++ capturedOf (placedT E t c i) t .w).contains x
        = false := by
      cases hc' : (capturedOf (placedT E t c i) t .b ++ capturedOf (placedT E t c i) t .w).contains x
      · rfl
      · exact absurd (hiff.mp (List.mem_append.mp (List.contains_iff_mem.mp hc'))) hR
    rw [hc]; simp [hR]

/-- A chain with a liberty, holding no q-stone, keeps a liberty through a round. -/
theorem lib_stays (X : Display n) (t x : Nat) (hxb : x ∈ allIdx n) {k : DKind}
    (hk : kindAt X x = some k) (hkr : k ≠ .r) (hlib : noLibD X (componentD X x) = false) :
    noLibD (basicCap X t) (componentD (basicCap X t) x) = false := by
  rcases (noLibD_eq_false_iff X _).mp hlib with ⟨q, hqb, hqe, w, hw, hadj⟩
  have hqe' : occD (basicCap X t) q = false :=
    occ_false_of_kind (basicCap_kind_none X t q (kind_none_of_occ_false hqe))
  have hsub : ∀ m, m ∈ componentD X x → m ∈ componentD (basicCap X t) x :=
    componentD_transport_rel X (basicCap X t) k x hk (fun m hm => by
      rw [kind_of_get (chain_stays X t x hxb hk hkr hlib m hm)]
      exact componentD_kind X x k hk m hm)
  exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe', w, hsub w hw, hadj⟩

/-- After the first round, Z is clean again. -/
theorem ZoneMove.round_clean (h : ZoneMove E Z t c i) :
    CleanZ (basicCap (placedT E t c i) t) Z := by
  intro x hx
  have hg := h.round_get hx
  have hxb := h.zb x hx
  have hnr : kindAt (placedT E t c i) x ≠ some .r := by
    by_cases hxi : x = i
    · rw [hxi, h.ikind]; intro e; exact h.cr (Option.some.inj e)
    · rw [pT_kind_ne E t c i x hxi]; exact (h.clean x hx).1
  by_cases hR : Removed (placedT E t c i) c i x
  · have hn : (basicCap (placedT E t c i) t).get x = none := by rw [hg]; simp [hR]
    refine ⟨by rw [kind_none_of_get hn]; simp, fun hocc => ?_⟩
    unfold occD at hocc; rw [hn] at hocc; exact absurd hocc (by simp)
  · have hs : (basicCap (placedT E t c i) t).get x = (placedT E t c i).get x := by rw [hg]; simp [hR]
    have hkx := kind_of_get hs
    refine ⟨by rw [hkx]; exact hnr, fun hocc => ?_⟩
    have hocc0 : occD (placedT E t c i) x = true := by rw [← occ_of_get hs]; exact hocc
    cases hk : kindAt (placedT E t c i) x with
    | none => exact absurd hocc0 (by rw [occ_false_of_kind hk]; simp)
    | some k =>
      have hkr : k ≠ .r := fun e => hnr (by rw [hk, e])
      cases hnl : noLibD (placedT E t c i) (componentD (placedT E t c i) x) with
      | false => exact lib_stays _ t x hxb hk hkr hnl
      | true =>
        rcases kind_c_or_opp c k h.cr hkr with hkc | hko
        · rw [hkc] at hk
          by_cases hxi : x ∈ componentD (placedT E t c i) i
          · -- the chain of i, without liberty, not removed: the move captured next to it
            have hsame := componentD_eq_mem _ i x c (h.zb i h.iz) h.ikind hxi
            have hnli : noLibD (placedT E t c i) (componentD (placedT E t c i) i) = true := by
              rw [← noLibD_congr _ _ _ hsame]; exact hnl
            have hd : DeadAdj (placedT E t c i) c i :=
              Classical.byContradiction fun hnd => hR (Or.inr ⟨hxi, hnli, hnd⟩)
            have hin := h.trapped_in h.iz h.ikind hnli
            rcases hd with ⟨z, hzb, hzk, hznl, y, hy, hadj⟩
            have hzZ : Z z := by
              by_cases hz : Z z
              · exact hz
              · have := h.wall_lib (hin y hy) hzb hadj hz
                rw [hznl] at this; exact absurd this (by simp)
            have hzg := h.round_get hzZ
            have hzn : (basicCap (placedT E t c i) t).get z = none := by
              rw [hzg]; simp [show Removed (placedT E t c i) c i z from Or.inl ⟨hzk, hznl⟩]
            -- the chain of i keeps its stones; z is now its liberty
            have hkeep : ∀ m, m ∈ componentD (placedT E t c i) x →
                kindAt (basicCap (placedT E t c i) t) m = some c := by
              intro m hm
              have hmi : m ∈ componentD (placedT E t c i) i := (hsame m).mp hm
              have hmZ := hin m hmi
              have hmk := componentD_kind _ i c h.ikind m hmi
              have hmR : ¬ Removed (placedT E t c i) c i m := by
                rintro (⟨hk', _⟩ | ⟨_, _, hnd⟩)
                · rw [hmk] at hk'; exact opp_ne h.cr (Option.some.inj hk').symm
                · exact hnd ⟨z, hzb, hzk, hznl, y, hy, hadj⟩
              have hmg : (basicCap (placedT E t c i) t).get m = (placedT E t c i).get m := by
                rw [h.round_get hmZ]; simp [hmR]
              rw [kind_of_get hmg]; exact hmk
            have hsub := componentD_transport_rel _ (basicCap (placedT E t c i) t) c x hk hkeep
            exact (noLibD_eq_false_iff _ _).mpr ⟨z, hzb, by unfold occD; rw [hzn]; rfl, y,
                hsub y ((hsame y).mpr hy), hadj⟩
          · rw [h.own_lib hx hk hxi] at hnl; exact absurd hnl (by simp)
        · rw [hko] at hk; exact absurd (Or.inl ⟨hk, hnl⟩) hR

/-- **The whole turn on Z**: the stages leave Z as the first round left it, and clean. -/
theorem ZoneMove.resolve (h : ZoneMove E Z t c i) :
    (∀ x, Z x → (stages (t+1) (placedT E t c i) t).get x =
      (basicCap (placedT E t c i) t).get x) ∧
    CleanZ (stages (t+1) (placedT E t c i) t) Z := by
  have hB := h.round_clean
  have hX : (∀ x, Z x → (capFix (n*n+1) (placedT E t c i) t).get x =
      (basicCap (placedT E t c i) t).get x) ∧ CleanZ (capFix (n*n+1) (placedT E t c i) t) Z := by
    simp only [capFix]
    by_cases htest : (basicCap (placedT E t c i) t == placedT E t c i) = true
    · rw [if_pos htest]
      have he := display_eq_of_beq htest
      rw [he] at hB ⊢
      exact ⟨fun _ _ => rfl, hB⟩
    · rw [if_neg htest]
      exact capFix_clean (n*n) h.zb hB t
  simp only [stages]
  have htz : (t == 0) = false := by
    cases t with
    | zero => exact absurd h.ht (by omega)
    | succ t' => rfl
  rw [htz]
  simp only [Bool.false_eq_true, if_false]
  by_cases htest : (capFix (n*n+1) (placedT E t c i) t == placedT E t c i) = true
  · rw [if_pos htest]
    have he := display_eq_of_beq htest
    rw [he] at hX
    exact hX
  · rw [if_neg htest]
    have h2 := stages_clean t h.zb hX.2 (t-1)
    exact ⟨fun x hx => (h2.1 x hx).trans (hX.1 x hx), h2.2⟩

/-- Black moves at i in Z. -/
theorem ZoneMove.resolve_b (h : ZoneMove E Z t .b i) :
    (∀ x, Z x → (resolveTurn E t (some i) none).get x = (basicCap (placedT E t .b i) t).get x) ∧
    CleanZ (resolveTurn E t (some i) none) Z := h.resolve

/-- White moves at i in Z. -/
theorem ZoneMove.resolve_w (h : ZoneMove E Z t .w i) :
    (∀ x, Z x → (resolveTurn E t none (some i)).get x = (basicCap (placedT E t .w i) t).get x) ∧
    CleanZ (resolveTurn E t none (some i)) Z := h.resolve

end

end SgoZone
