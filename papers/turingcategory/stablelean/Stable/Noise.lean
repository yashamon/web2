import Stable.PenroseExamples

/-!
# Section A.4: noise

Section A.4 of the manuscript says that Theorem A.3 holds relative to a source of
true noise, and leaves the details to this project.  Let `Ξ ⊂ ℕ` be the record of the noise, and
let `D` be its diagram: the sentences which say, for each `n`, whether `n ∈ Ξ`.

**The instance.**  Every theorem of this project is proved for an arbitrary `M : TuringModel`, an
arbitrary `A : Arith M`, an arbitrary language `Z` and an arbitrary set `ZFC` of sentences of `Z`.
The statements relative to the noise are the instances with:

* `M`: Turing machines with oracle `Ξ`.  `M.run T n k` is the output of `T` on `n` within `k`
  steps, with oracle `Ξ`; a map is computable in `M` iff it is computable from `Ξ`.
* `A`: the language `𝓐` with a predicate symbol for `Ξ`.  `A.TrueN` is truth in `(ℕ, Ξ)`, and
  `A.Q` is `Q ∪ D`.  The classes `Σₙ`, `Πₙ` are those of this language.
* `Z`: the language `𝓩` with a constant symbol for `Ξ`, and `iAZ` the standard interpretation,
  with the predicate read through the constant.
* `Dz`: the diagram read in set theory, `D* = {d* | d ∈ D}`.

That this `M` satisfies the fields of `TuringModel`, and this `A` the fields of `Arith`, is
classical: computability relative to an oracle has a universal machine and the s-m-n property;
relations computable from `Ξ` are represented in `(ℕ, Ξ)`; the truth of a bounded sentence is
decidable from `Ξ`; and `Q ∪ D` proves the true bounded sentences and refutes the false ones.
**None of this is verified here.**  The package `model/` verifies the fields of `TuringModel` for
Mathlib's partial recursive functions only, that is with no oracle.

**What is verified.**  The mathematician is not asked to know the outcomes, so `𝓗 = T₀^s` need not
contain `D*`.  For a set `Dz` of sentences of `Z` which is computable in `M`:

* `exists_Dg`, `Tdiag`, `Tdiag_Ts`: a total computable map `𝒯 → 𝒯`, `T ↦ Dg (T)`, s.t. `Dg (T)`
  stably enumerates the deductive closure of `T^s ∪ Dz`.  In the instance `D*` is computable in
  `M`: it is decidable from `Ξ`.
* `Tplus_Tdiag_Ts`: `((Dg T₀)⁺)^s = {b ∈ Σ̂₂ | T₀^s ∪ Dz ∪ {ε} ⊢ b*}`.
* `penrose_noise`: the statement of Remark A.4 with the diagram.  If `T₀` stably enumerates `𝓗 ⊇ ZFC`, and `𝓗`
  contains the sentence `pen` of axiom (3), then `{b ∈ Σ̂₂ | 𝓗 ∪ Dz ∪ {ε} ⊢ b*}` is not
  `1`-consistent.  It is `penrose_family` for the machine `Dg (T₀)` and for `ZFC ∪ Dz` in place of
  `ZFC`.
* `corollary_penrose_noise`: Theorem A.3 with the diagram.  If moreover `𝓗` is sound and the
  sentences of `Dz` are true, then `𝓗` does not contain `pen`.

The manuscript sketches the same statement through Corollary 5.21, with the relation
`R' = {(z, ε ∧ d → z)}`, `d` a finite conjunction of sentences of `D*`.  Here the diagram is
added to the theory instead: the deductive closure of `𝓗 ∪ D*` is stably enumerated by `Dg (T₀)`.
The set in the conclusion is the same.

As in `penrose_family`, the claims of `ZFC`-provability are hypotheses: `hcon` is (5.12) for the
machine `(Dg T₀)⁺`, and `hpen` says that `ZFC ∪ Dz ∪ {ε, pen} ⊢ con`.  In the instance `pen` is the
sentence of axiom (3) relative to the noise, and `1`-consistency is that of `A`, so with `Q ∪ D`
in place of `Q`.
-/

namespace Stable

open Classical

variable {M : TuringModel} {A : Arith M} {Z : Language M}

section Noise

variable (Dz : Z.Sent → Prop)

/-- `(T, z, u, v) ∈ R_D` iff `(T, z, u, v) ∈ R_𝓩` (Definition 3.14) or `z ∈ Dz`. -/
def RD (T : M.Code) (z : Z.Sent) (u v : ℕ) : Prop := RB (M := M) Z.Sent T z u v ∨ Dz z

theorem compSet_RD (hD : CompSet M Dz) :
    CompSet M (fun q : M.Code × Z.Sent × ℕ × ℕ => RD Dz q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  (compSet_RB (M := M) (B := Z.Sent)).or (hD.comp (compT_fst.comp compT_snd))

/-- `S_{R_D} (T) = T^s ∪ Dz`. -/
theorem SR_RD_iff (T : M.Code) (z : Z.Sent) :
    SR (RD Dz) T z ↔ TStable (M := M) T z ∨ Dz z := by
  rw [tStable_iff_SR_RB]
  constructor
  · rintro ⟨u, hu⟩
    by_cases hz : Dz z
    · exact Or.inr hz
    · exact Or.inl ⟨u, fun v => (hu v).resolve_right hz⟩
  · rintro (⟨u, hu⟩ | hz)
    · exact ⟨u, fun v => Or.inl (hu v)⟩
    · exact ⟨0, fun _ => Or.inr hz⟩

/-- For `Dz` computable in `M`: a total computable `Dg : 𝒯 → 𝒯` s.t. `Dg (T)` stably enumerates the
deductive closure of `T^s ∪ Dz`. -/
theorem exists_Dg (hD : CompSet M Dz) : ∃ Dg : M.Code → M.Code, CompT M Dg ∧ ∀ T (z : Z.Sent),
    Ts (M := M) Z.Sent (Dg T) z ↔ Z.Deriv (fun β => Ts (M := M) Z.Sent T β ∨ Dz β) z := by
  obtain ⟨U, hU, hU'⟩ := exists_stabMachine (M := M) (B := Z.Sent) Z.infinite (compSet_RD Dz hD)
  obtain ⟨C, hC, hC'⟩ := exists_C (M := M) (L := Z)
  refine ⟨fun T => C (U T), hC.comp hU, fun T z => ?_⟩
  rw [(hC' (U T)).2.2 z]
  have h : ∀ β, Ts (M := M) Z.Sent (U T) β ↔ (Ts (M := M) Z.Sent T β ∨ Dz β) := fun β => by
    rw [Ts_def, (hU' T).2.2 β, SR_RD_iff, Ts_def]
  exact ⟨Z.deriv_mono fun β hβ => (h β).1 hβ, Z.deriv_mono fun β hβ => (h β).2 hβ⟩

/-- The machine `Dg (T)`: it stably enumerates the deductive closure of `T^s ∪ Dz`. -/
noncomputable def Tdiag (hD : CompSet M Dz) : M.Code → M.Code := Classical.choose (exists_Dg Dz hD)

theorem Tdiag_compT (hD : CompSet M Dz) : CompT M (Tdiag Dz hD) :=
  (Classical.choose_spec (exists_Dg Dz hD)).1

theorem Tdiag_Ts (hD : CompSet M Dz) (T : M.Code) (z : Z.Sent) :
    Ts (M := M) Z.Sent (Tdiag Dz hD T) z ↔
      Z.Deriv (fun β => Ts (M := M) Z.Sent T β ∨ Dz β) z :=
  (Classical.choose_spec (exists_Dg Dz hD)).2 T z

theorem Tdiag_closed (hD : CompSet M Dz) (T : M.Code) :
    Z.Closed (Ts (M := M) Z.Sent (Tdiag Dz hD T)) := fun α h => by
  rw [Tdiag_Ts]
  exact Z.deriv_cut (fun β hβ => (Tdiag_Ts Dz hD T β).1 hβ) h

variable (iAZ : Translation A.toLanguage Z) (hB2 : CompSet M (A.BoolComb 2)) (eps : Z.Sent)
  (hf : @CompT M {b // A.BoolComb 2 b} Z.Sent (Enc.restrict (A.BoolComb 2) hB2) Z.enc
    (fun σ => Z.imp eps (iAZ.i σ.1)))

/-- `((Dg T₀)⁺)^s = {b ∈ Σ̂₂ | T₀^s ∪ Dz ∪ {ε} ⊢ b*}`. -/
theorem Tplus_Tdiag_Ts (hD : CompSet M Dz) (T₀ : M.Code) (b : A.Sent) :
    Ts (M := M) A.Sent (Tplus iAZ hB2 eps hf (Tdiag Dz hD T₀)) b ↔
      A.BoolComb 2 b ∧
        Z.Deriv (Z.ext (fun β => Ts (M := M) Z.Sent T₀ β ∨ Dz β) eps) (iAZ.i b) := by
  rw [Tplus_Ts_closed iAZ hB2 eps hf _ (Tdiag_closed Dz hD T₀)]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · refine Z.deriv_cut (fun β hβ => ?_) h
    rcases hβ with hβ | rfl
    · exact Z.deriv_ext_of eps ((Tdiag_Ts Dz hD T₀ β).1 hβ)
    · exact Z.deriv_ext_self _ _
  · refine Z.deriv_mono (fun β hβ => ?_) h
    rcases hβ with hβ | rfl
    · exact Or.inl ((Tdiag_Ts Dz hD T₀ β).2 (Z.deriv_of_mem hβ))
    · exact Or.inr rfl

/-- Section A.4: the statement of Remark A.4 with the diagram.  `T₀` stably enumerates `𝓗 = T₀^s`, which contains
`ZFC`.  `Dz` is the diagram of the noise read in set theory, computable in `M`.  `pen ∈ 𝓗` is the
sentence of axiom (3).  `hcon`, `hpen`: the claims of provability, from `ZFC ∪ Dz`, as in
`penrose_family`.  Then `{b ∈ Σ̂₂ | 𝓗 ∪ Dz ∪ {ε} ⊢ b*}`, which is `((Dg T₀)⁺)^s` by
`Tplus_Tdiag_Ts`, is not `1`-consistent. -/
theorem penrose_noise (hD : CompSet M Dz) (ZFC : Z.Sent → Prop) (T₀ : M.Code)
    (hZFC : ∀ β, ZFC β → Ts (M := M) Z.Sent T₀ β)
    (con pen : Z.Sent)
    (hcon : Z.Deriv (fun β => (ZFC β ∨ Dz β) ∨ β = con)
      (iAZ.i (G₀ A (Tplus iAZ hB2 eps hf (Tdiag Dz hD T₀)))))
    (hpen : Z.Deriv (fun β => (ZFC β ∨ Dz β) ∨ β = eps ∨ β = pen) con)
    (h3 : Ts (M := M) Z.Sent T₀ pen) :
    ¬ A.OneConsistent (Ts (M := M) A.Sent (Tplus iAZ hB2 eps hf (Tdiag Dz hD T₀))) :=
  penrose_family iAZ hB2 eps hf (fun β => ZFC β ∨ Dz β) (Tdiag Dz hD T₀) (Tdiag_closed Dz hD T₀)
    (fun β hβ => (Tdiag_Ts Dz hD T₀ β).2
      (Z.deriv_of_mem (hβ.elim (fun h => Or.inl (hZFC β h)) Or.inr)))
    con pen hcon hpen ((Tdiag_Ts Dz hD T₀ pen).2 (Z.deriv_of_mem (Or.inl h3)))

/-- Section A.4: Theorem A.3 with the diagram.  As in `penrose_noise`, and moreover: `𝓗` is
sound, the sentences of `Dz` are true, `ε` is true, and `ZFC ∪ Dz ⊢ q*` for every `q ∈ A.Q`.  In
the instance `A.Q = Q ∪ D`, so this holds.  Then `𝓗` does not contain `pen`.  So a sound theory
which satisfies axioms (1)–(3) relative to the noise is not stably enumerated by any machine of
`M`. -/
theorem corollary_penrose_noise (tr : Truth iAZ) (hD : CompSet M Dz) (ZFC : Z.Sent → Prop)
    (T₀ : M.Code) (hZFC : ∀ β, ZFC β → Ts (M := M) Z.Sent T₀ β)
    (hsound : ∀ β, Ts (M := M) Z.Sent T₀ β → tr.TrueU β) (hDtrue : ∀ β, Dz β → tr.TrueU β)
    (heps : tr.TrueU eps)
    (hZQ : ∀ q, A.Q q → Z.Deriv (fun β => ZFC β ∨ Dz β) (iAZ.i q))
    (con pen : Z.Sent)
    (hcon : Z.Deriv (fun β => (ZFC β ∨ Dz β) ∨ β = con)
      (iAZ.i (G₀ A (Tplus iAZ hB2 eps hf (Tdiag Dz hD T₀)))))
    (hpen : Z.Deriv (fun β => (ZFC β ∨ Dz β) ∨ β = eps ∨ β = pen) con) :
    ¬ Ts (M := M) Z.Sent T₀ pen := fun h3 =>
  corollary_penrose iAZ hB2 eps hf tr (fun β => ZFC β ∨ Dz β) (Tdiag Dz hD T₀)
    (Tdiag_closed Dz hD T₀)
    (fun β hβ => (Tdiag_Ts Dz hD T₀ β).2
      (Z.deriv_of_mem (hβ.elim (fun h => Or.inl (hZFC β h)) Or.inr)))
    (fun β hβ => tr.sound _ _ (fun γ hγ => hγ.elim (hsound γ) (hDtrue γ))
      ((Tdiag_Ts Dz hD T₀ β).1 hβ))
    heps hZQ con pen hcon hpen ((Tdiag_Ts Dz hD T₀ pen).2 (Z.deriv_of_mem (Or.inl h3)))

end Noise

end Stable
