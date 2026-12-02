/- SgoSafeZ.lean — safe is alive, inside a sealed clean zone of any display.

   Part of the clean-zone proof of the checkmate count (PLAN_MATEZ.md,
   step 5, glued). D is any display (q-stones, standoffs allowed outside
   Z); Z is clean and sealed by a wall (`SgoZoneRun.ZInv`). A black
   stone p of Z that White, moving in Z with Black passing, never
   captures lies in an alive set of D (`zsafe_alive`).

   The proof. `cleanD D Z`: keep Z and the white chains of the wall
   stones, empty the rest. It is a position with a zone (`clean_zpos`):
   no q-stones, every chain has a liberty, the wall chains keep their
   liberty outside Z. White's runs in Z act on Z alike on D and on the
   cleaned display (`SgoZoneRun.zrun_agree`); on the cleaned display
   they are the classical runs (`SgoSolo.run_sgo`). So p is safe there,
   and `SgoSoloZ.zsafe_or_captured` gives an alive set with holes in Z.
   It is alive on D too: D and the cleaned display agree on Z and on
   the black chains of Z (`alive_transfer`).
-/
import SgoSoloZ
import SgoZoneRun

open SgoGo SgoDisplay SgoInv SgoLife SgoZone SgoZoneRun SgoSolo SgoSoloZ

namespace SgoSafeZ

variable {n : Nat}

/-- A white stone of D in the chain of a neighbor of Z outside Z. -/
def KeepW (D : Display n) (Z : Nat → Prop) (x : Nat) : Prop :=
  kindAt D x = some .w ∧
    ∃ u v, Z u ∧ v ∈ allIdx n ∧ adjI n v u = true ∧ ¬ Z v ∧ x ∈ componentD D v

open Classical in
/-- The cleaned display: Z and the wall chains as on D, the rest empty. -/
noncomputable def cleanD (D : Display n) (Z : Nat → Prop) : Display n :=
  ⟨(Array.range (n*n)).map fun q => if Z q ∨ KeepW D Z q then D.get q else none⟩

section
variable {D : Display n} {Z : Nat → Prop}

open Classical in
theorem get_clean (hw : WFD D) (q : Nat) :
    (cleanD D Z).get q = if Z q ∨ KeepW D Z q then D.get q else none := by
  unfold cleanD
  rw [get_map_range]
  by_cases hq : q < n*n
  · rw [if_pos hq]
  · rw [if_neg hq, SgoLife.get_oob D hw q hq]
    split <;> rfl

open Classical in
theorem kind_clean (hw : WFD D) (q : Nat) :
    kindAt (cleanD D Z) q = if Z q ∨ KeepW D Z q then kindAt D q else none := by
  unfold kindAt
  rw [get_clean hw q]
  split <;> rfl

theorem clean_wfd : WFD (cleanD D Z) := by
  show ((Array.range (n*n)).map _).size = n*n
  simp

theorem clean_kept (hw : WFD D) {q : Nat} (h : Z q ∨ KeepW D Z q) :
    kindAt (cleanD D Z) q = kindAt D q := by
  rw [kind_clean hw q, if_pos h]

theorem clean_sub (hw : WFD D) {q : Nat} {k : DKind} (h : kindAt (cleanD D Z) q = some k) :
    kindAt D q = some k := by
  rw [kind_clean hw q] at h
  split at h
  · exact h
  · exact absurd h (by simp)

theorem clean_empty (hw : WFD D) {q : Nat} (h : kindAt D q = none) : kindAt (cleanD D Z) q = none := by
  rw [kind_clean hw q]
  split
  · exact h
  · rfl

theorem clean_stamps (hw : WFD D) {t : Nat} (ht : 1 ≤ t) (hst : StampsBelow D t) :
    StampsBelow (cleanD D Z) t := by
  intro q
  unfold stampAt
  rw [get_clean hw q]
  split
  · exact hst q
  · show 0 < t
    omega

theorem clean_agree (hw : WFD D) : AgreeZ (cleanD D Z) D Z :=
  fun _ hx => clean_kept hw (Or.inl hx)

/-- The chain of a wall stone is kept whole. -/
theorem wall_keep (hw : WFD D) (hW : Wall D Z) {u v : Nat} (hu : Z u) (hvb : v ∈ allIdx n)
    (hadj : adjI n v u = true) (hv : ¬ Z v) :
    ∀ m, m ∈ componentD D v → kindAt (cleanD D Z) m = some .w := by
  intro m hm
  have hvw := (hW u v hu hvb hadj hv).1
  have hmw := componentD_kind D v .w hvw m hm
  rw [clean_kept hw (Or.inr ⟨hmw, u, v, hu, hvb, hadj, hv, hm⟩)]
  exact hmw

/-- On the cleaned display a wall chain keeps its liberty outside Z. -/
theorem wall_lib (hw : WFD D) (hW : Wall D Z) {u v : Nat} (hu : Z u) (hvb : v ∈ allIdx n)
    (hadj : adjI n v u = true) (hv : ¬ Z v) :
    kindAt (cleanD D Z) v = some .w ∧
    ∃ q, ¬ Z q ∧ q ∈ allIdx n ∧ occD (cleanD D Z) q = false ∧
      ∃ r, r ∈ componentD (cleanD D Z) v ∧ adjI n q r = true := by
  rcases hW u v hu hvb hadj hv with ⟨hvw, q, hq, hqb, hqe, r, hr, hqr⟩
  have hkeep := wall_keep hw hW hu hvb hadj hv
  refine ⟨hkeep v (componentD_mem_self D v .w hvw), q, hq, hqb, ?_, r, ?_, hqr⟩
  · exact occ_false_of_kind (clean_empty hw (kind_none_of_occ_false hqe))
  · exact componentD_transport_rel D _ .w v hvw hkeep r hr

theorem clean_wall (hw : WFD D) (hW : Wall D Z) : Wall (cleanD D Z) Z :=
  fun _ _ hu hvb hadj hv => wall_lib hw hW hu hvb hadj hv

/-- A white chain of the cleaned display through a wall stone has a liberty. -/
theorem wall_chain_lib (hw : WFD D) (hW : Wall D Z) {u v x : Nat} (hu : Z u)
    (hvb : v ∈ allIdx n) (hadj : adjI n v u = true) (hv : ¬ Z v) (hxb : x ∈ allIdx n)
    (hxk : kindAt (cleanD D Z) x = some .w) (hvx : v ∈ componentD (cleanD D Z) x) :
    noLibD (cleanD D Z) (componentD (cleanD D Z) x) = false := by
  rcases wall_lib hw hW hu hvb hadj hv with ⟨_, q, _, hqb, hqe, r, hr, hqr⟩
  have heq := componentD_eq_mem _ x v .w hxb hxk hvx
  exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqe, r, (heq r).mp hr, hqr⟩

/-- **The cleaned display is a position with the zone Z.** -/
theorem clean_zpos (hZb : ∀ x, Z x → x ∈ allIdx n) {t : Nat} (hD : ZInv D Z t) :
    ZPos Z (cleanD D Z) := by
  have hw := hD.wf
  have hag := clean_agree (Z := Z) hw
  have hsQ : Seal (cleanD D Z) Z := (clean_wall hw hD.wall).seal
  have hsD : Seal D Z := hD.wall.seal
  have hcl : IsClassical (cleanD D Z) := by
    intro x hx
    rw [kind_clean hw x] at hx
    split at hx
    · rename_i h
      rcases h with h | h
      · exact (hD.clean x h).1 hx
      · rw [h.1] at hx; exact absurd hx (by decide)
    · exact absurd hx (by simp)
  refine ⟨⟨clean_wfd, hcl, ?_⟩, fun x hx => mem_allIdx.mp (hZb x hx), ?_, ?_, ?_⟩
  · -- every chain has a liberty
    intro x hx
    cases hk : kindAt (cleanD D Z) x with
    | none => rw [occ_false_of_kind hk] at hx; exact absurd hx (by simp)
    | some k =>
      have hxb : x ∈ allIdx n := by
        apply Classical.byContradiction
        intro hb
        rw [kind_clean hw x, SgoSolo.kind_oob hw (fun h => hb (mem_allIdx.mpr h))] at hk
        split at hk <;> exact absurd hk (by simp)
      by_cases hxZ : Z x
      · by_cases hex : Exits (cleanD D Z) Z x
        · rcases first_exit hsQ hxZ hk hex with ⟨u, v, hu, hv, hvb, hadj, hkw, hvc⟩
          rw [hkw] at hk
          exact wall_chain_lib hw hD.wall hu hvb hadj hv hxb hk hvc
        · have hc := comp_iff hag hsQ hsD hxZ hk hex
          rw [noLib_agree hag hsQ hsD (fun r hr => comp_in hex hr), noLibD_congr _ _ _ hc]
          exact (hD.clean x hxZ).2 (by rw [← occ_eq_of_kind (hag x hxZ)]; exact hx)
      · rw [kind_clean hw x] at hk
        split at hk
        · rename_i h
          rcases h with h | ⟨hxw, u, v, hu, hvb, hadj, hv, hxv⟩
          · exact absurd h hxZ
          · have hkeep := wall_keep hw hD.wall hu hvb hadj hv
            have hxv' : x ∈ componentD (cleanD D Z) v :=
              componentD_transport_rel D _ .w v (hD.wall u v hu hvb hadj hv).1 hkeep x hxv
            have hvw : kindAt (cleanD D Z) v = some .w :=
              hkeep v (componentD_mem_self D v .w (hD.wall u v hu hvb hadj hv).1)
            have hxk : kindAt (cleanD D Z) x = some .w := hkeep x hxv
            have heq := componentD_eq_mem _ v x .w hvb hvw hxv'
            exact wall_chain_lib hw hD.wall hu hvb hadj hv hxb hxk
              ((heq v).mpr (componentD_mem_self _ v .w hvw))
        · exact absurd hk (by simp)
  · -- no black stone outside Z
    intro x hx hb
    rw [kind_clean hw x] at hb
    split at hb
    · rename_i h
      rcases h with h | h
      · exact hx h
      · rw [h.1] at hb; exact absurd hb (by decide)
    · exact absurd hb (by simp)
  · exact hsQ
  · -- a white stone outside Z is in a wall chain, which has a liberty outside Z
    intro x hx hxw
    have hxD := clean_sub hw hxw
    rw [kind_clean hw x] at hxw
    split at hxw
    · rename_i h
      rcases h with h | ⟨_, u, v, hu, hvb, hadj, hv, hxv⟩
      · exact absurd h hx
      · rcases wall_lib hw hD.wall hu hvb hadj hv with ⟨hvw, q, hq, hqb, hqe, r, hr, hqr⟩
        have hkeep := wall_keep hw hD.wall hu hvb hadj hv
        have hxv' : x ∈ componentD (cleanD D Z) v :=
          componentD_transport_rel D _ .w v (hD.wall u v hu hvb hadj hv).1 hkeep x hxv
        have heq := componentD_eq_mem _ v x .w hvb hvw hxv'
        exact ⟨q, r, hqb, hq, kind_none_of_occ_false hqe, (heq r).mpr hr, hqr⟩
    · exact absurd hxw (by simp)

/-- The cleaned display has the setting of a run. -/
theorem clean_zinv (hZb : ∀ x, Z x → x ∈ allIdx n) {t : Nat} (hD : ZInv D Z t) :
    ZInv (cleanD D Z) Z t := by
  have hP := (clean_zpos hZb hD).pos
  refine ⟨clean_wfd, hD.ht, clean_stamps hD.wf hD.ht hD.st, ?_, clean_wall hD.wf hD.wall⟩
  intro x _
  exact ⟨hP.classical x, fun hx => hP.legal x hx⟩

/-- An alive set of the cleaned display, inside Z, is alive on D. -/
theorem alive_transfer {t : Nat} (hD : ZInv D Z t) {F : Nat → Bool} {H : Nat → Nat}
    (hcl : IsClassical (cleanD D Z))
    (hal : Alive (cleanD D Z) F H) (hF : ∀ i, F i = true → Z i) (hH : ∀ e, H e ≠ 0 → Z e) :
    Alive D F H := by
  have hw := hD.wf
  have hag := clean_agree (Z := Z) hw
  have hsQ : Seal (cleanD D Z) Z := (clean_wall hw hD.wall).seal
  have hsD : Seal D Z := hD.wall.seal
  have hnr : ∀ i, F i = true → kindAt D i ≠ some .r := fun i hi h =>
    hcl i (by rw [hag i (hF i hi)]; exact h)
  refine ⟨⟨hal.pre.board, ?_, ?_, ?_, hal.pre.holeB, hal.pre.holeOut, hal.pre.holeNb, ?_, ?_⟩,
    ?_, ?_⟩
  · intro i hi
    rw [← hag i (hF i hi)]
    exact hal.pre.stone i hi
  · intro i _ hi hk
    exact absurd hk (hnr i hi)
  · intro i _ hi hk
    exact absurd hk (hnr i hi)
  · intro i hi hk
    have hkQ : kindAt (cleanD D Z) i = some .b := by rw [hag i (hF i hi)]; exact hk
    have hc := comp_iff hag hsQ hsD (hF i hi) hkQ (black_stays hsQ (hF i hi) hkQ)
    rcases hal.pre.bholes i hi hkQ with ⟨a, b, ha, hb, hab, hea, heb, hca, hcb⟩
    refine ⟨a, b, ha, hb, hab, hea, heb, fun e he => ?_, fun e he => ?_⟩
    · rcases hca e he with ⟨p, hp, hadj⟩
      exact ⟨p, (hc p).mp hp, hadj⟩
    · rcases hcb e he with ⟨p, hp, hadj⟩
      exact ⟨p, (hc p).mp hp, hadj⟩
  · intro i hi hk
    exact absurd hk (hnr i hi)
  · intro e he
    rw [← hag e (hH e he)]
    exact hal.kinds e he
  · intro e he
    rcases hal.room e he with ⟨e', he', hk⟩
    have hne : H e' ≠ 0 := by rw [he']; exact he
    exact ⟨e', he', by rw [← hag e' (hH e' hne)]; exact hk⟩

/-- **Safe is alive, in a sealed clean zone.** D: any display with the setting of a run for the
    zone Z (well formed, stamps below t, Z clean, every neighbor of Z outside Z a white stone
    whose chain has an empty neighbor outside Z). A black stone p of Z that every run of White
    with moves in Z, Black passing, leaves black, lies in an alive set of D, with holes in Z. -/
theorem zsafe_alive (hZb : ∀ x, Z x → x ∈ allIdx n) {t : Nat} (hD : ZInv D Z t)
    {p : Nat} (hpZ : Z p)
    (hsafe : ∀ is : List Nat, (∀ i, i ∈ is → Z i) → LegalRun D t (is.map some) →
      kindAt (whiteRun D t (is.map some)) p = some .b) :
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
    have h1 := run_sgo is (cleanD D Z) Q' (cleanD D Z) t hZP.pos clean_wfd (fun _ => rfl)
      hQI.st hD.ht (fun i hi => (hb i hi).2) hrun
    have h2 := zrun_agree hZb is D (cleanD D Z) t t (fun i hi => (hb i hi).1) hD hQI
      hag.symm h1.1
    have h3 := hsafe is (fun i hi => (hb i hi).1) h2.1
    rw [h2.2.1 p hpZ, h1.2 p] at h3
    exact hQ' h3

end

end SgoSafeZ
