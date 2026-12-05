import Stable.Penrose

/-!
# Appendix A: Lemma A.2, Theorem A.3, Lemma A.5 and Examples A.9–A.9

Appendix A fixes a Grothendieck universe `𝒰`.  A sentence of `𝓩` is true if it holds in `𝒰`, and a
set of sentences is sound if its sentences are true.  This project has no structures for `𝓩`.  So
truth in `𝒰` enters as an abstract predicate, the structure `Truth`: a set `TrueU` of sentences of
`𝓩` which is closed under derivations, with `a*` true iff `ℕ ⊨ a`.  This is all that the
manuscript uses of `𝒰` in Lemma A.2, in Theorem A.3 and in the examples.  In the manuscript of
5 December 2026 the former Theorem A.2 and Corollary A.3 are one theorem, Theorem A.3; the former
Lemma A.4 is Lemma A.5, and the former Examples A.5–A.7 are Examples A.7–A.9.  The names here are
kept.

* `plus_oneConsistent`: Lemma A.2 (`lemma_plusconsistent`).  For a sound, deductively closed set
  `F` of sentences of `𝓩` which contains `ZFC`, and a true sentence `ε`, the set
  `F + ε = {b ∈ Σ̂₂ | (ε → b*) ∈ F}` is `1`-consistent.
* `corollary_penrose`: Theorem A.3 (`theorem_penrose`).  The manuscript states it for a
  Penrose pair `(𝓗, 𝓕)`: a set `𝓗` of sentences of `𝓩` and a family `𝓕`, taken with its definition,
  which satisfy axioms (1)–(3).  Here it has the form: a sound theory `𝓗` which is stably
  enumerated by a machine `T₀` and satisfies axioms (1) and (2) does not contain the sentence of
  axiom (3).  It is deduced as in the manuscript: `penrose_family` is what the proof shows before
  soundness enters (the statement of Remark A.4), and Lemma A.2 is its last paragraph.  The
  hypotheses of `ZFC`-provability are those of `penrose_family`.  Axiom (2) enters as the hypothesis that `ε_{T₀}` is true.
* `not_stablyEnum_of_arithFull`: Lemma A.5 (`lemma_truearithmetic`).  A set `F` of sentences of
  `𝓩` with `a* ∈ F` iff `ℕ ⊨ a` is not stably c.e.  The proof applies Corollary 5.20 to the graph
  of `a ↦ a*`, as in the manuscript.
* `HS`: the theory `𝓗_S`, the deductive closure of `ZFC ∪ {a* | a ∈ S}`, and `HN` = `𝓗_ℕ`, the
  case of all true sentences `S`.  `HS_sound`, `HN_arithFull`, `HN_not_stablyEnum`,
  `trueU_not_stablyEnum`: the theories of Example A.7 are sound and not stably c.e.
* `pen_mem_HN`: Example A.8.  If `ZFC` proves that the sentence of axiom (3) follows from `A*`,
  for a true sentence `A` of arithmetic, then `𝓗_ℕ` contains it.
* `arithFull_iff`, `HS_arithFull_iff`: Example A.9, the relation of its family to that of
  Example A.8.  A deductively closed theory is arithmetically full iff it is consistent and
  contains `𝓗_ℕ`; and `𝓗_S` is arithmetically full iff it is `𝓗_ℕ`.
* `closure_pen_not_member`: Example A.9, its last remark.  If the sentence of axiom (3) is true,
  the deductive closure of `ZFC` with this sentence is not a member of the family.
* `HS_compact`, `no_penrose_member`: Example A.9.  If `𝓗_S` contains a sentence, so does `𝓗_l` for
  a finite list `l` of elements of `S`.  So no `𝓗_S`, `S` a set of true sentences, contains the
  sentence of axiom (3), when each `𝓗_l` satisfies the hypotheses of Theorem A.3.

Not verified here: Lemma A.6 (`lemma_axiom3true`), on the truth of the sentence of axiom (3), as
this sentence is not constructed; that the families of the examples have definitions in `𝒰`; that the sentence
of axiom (3) is logically valid in Example A.7; and the equivalence, provable in `ZFC`, of that
sentence with `A*` in Example A.8.  These are statements about formulas of `𝓩`.  The hypothesis
`hQ`, that the axioms of `Q` are true in `ℕ`, is a standard fact which is not a field of `Arith`.
-/

namespace Stable

open Classical

variable {M : TuringModel} {A : Arith M} {Z : Language M}

/-- Truth in the universe `𝒰` of Appendix A, as far as it is used: a set of sentences of `𝓩`
closed under derivations, with `a*` true iff `ℕ ⊨ a`. -/
structure Truth (iAZ : Translation A.toLanguage Z) where
  /-- The sentences of `𝓩` true in `𝒰`. -/
  TrueU : Z.Sent → Prop
  /-- A sentence derivable from true sentences is true. -/
  sound : ∀ (F : Z.Sent → Prop) (α : Z.Sent), (∀ β, F β → TrueU β) → Z.Deriv F α → TrueU α
  /-- `a*` is true iff `ℕ ⊨ a`: the `ω` of `𝒰` is `ℕ`. -/
  star : ∀ a : A.Sent, TrueU (iAZ.i a) ↔ A.TrueN a

/-- A set of true sentences of arithmetic which proves the axioms of `Q` is `1`-consistent
(Lemma 6.6 (1)). -/
theorem Arith.oneConsistent_of_true (A : Arith M) {F : A.Sent → Prop}
    (hQ : ∀ q, A.Q q → A.Deriv F q) (hF : ∀ a, F a → A.TrueN a) : A.OneConsistent F :=
  (A.oneConsistent_iff_sigmaSound hQ).2 fun σ _ hd => A.sound F σ hF hd

/-! ### Lemma A.2 -/

/-- Lemma A.2 (`lemma_plusconsistent`).  `F` is a sound, deductively closed set of sentences of `𝓩`
which contains `ZFC`, and `eps` is a true sentence of `𝓩`.  `hZQ`: `ZFC ⊢ q*` for the axioms `q` of
`Q`.  Then `F + ε = {b ∈ Σ̂₂ | (ε → b*) ∈ F}` is `1`-consistent: it consists of true sentences and
contains the axioms of `Q`. -/
theorem plus_oneConsistent (iAZ : Translation A.toLanguage Z) (tr : Truth iAZ)
    (ZFC F : Z.Sent → Prop) (eps : Z.Sent) (hcl : Z.Closed F) (hZFC : ∀ β, ZFC β → F β)
    (hsound : ∀ β, F β → tr.TrueU β) (heps : tr.TrueU eps)
    (hZQ : ∀ q, A.Q q → Z.Deriv ZFC (iAZ.i q)) :
    A.OneConsistent (fun b => A.BoolComb 2 b ∧ F (Z.imp eps (iAZ.i b))) := by
  refine A.oneConsistent_of_true
    (fun q hq => A.deriv_of_mem ⟨Arith.BoolComb.axQ hq, ?_⟩) (fun b hb => ?_)
  · -- `(ε → q*) ∈ F`, as `ZFC ⊢ q*`
    exact hcl _ (Z.deriv_imp_intro
      (Z.deriv_of_mem (Or.inl (hcl _ (Z.deriv_mono hZFC (hZQ q hq))))))
  · -- `F ∪ {ε} ⊢ b*`, and the sentences of `F ∪ {ε}` are true
    refine (tr.star b).1 (tr.sound _ _ (fun β hβ => ?_) (Z.deriv_ext_of_imp (Z.deriv_of_mem hb.2)))
    rcases hβ with hβ | rfl
    · exact hsound β hβ
    · exact heps

/-! ### Theorem A.3 -/

section Corollary

variable (iAZ : Translation A.toLanguage Z) (hB2 : CompSet M (A.BoolComb 2)) (eps : Z.Sent)
  (hf : @CompT M {b // A.BoolComb 2 b} Z.Sent (Enc.restrict (A.BoolComb 2) hB2) Z.enc
    (fun σ => Z.imp eps (iAZ.i σ.1)))

/-- Theorem A.3 (`theorem_penrose`); Corollary A.3 up to release 0.4.15.  `T₀` stably enumerates `𝓗 = T₀^s`, which is deductively
closed and contains `ZFC` (axiom (1)), and is sound.  `eps ∈ 𝓩` stands for the sentence `ε_{T₀}`.
It is true: `T₀` stably enumerates `𝓗`, a member of the family (axiom (2)).  `hZQ`: `ZFC ⊢ q*` for
the axioms `q` of `Q`.  `hcon`, `hpen`: the hypotheses of `ZFC`-provability of
`penrose_family`.  Then `𝓗` does not contain `pen`, the sentence of axiom (3).  So a sound
theory which satisfies axioms (1)–(3) is not stably c.e. -/
theorem corollary_penrose (tr : Truth iAZ) (ZFC : Z.Sent → Prop) (T₀ : M.Code)
    (hcl : Z.Closed (Ts (M := M) Z.Sent T₀)) (hZFC : ∀ β, ZFC β → Ts (M := M) Z.Sent T₀ β)
    (hsound : ∀ β, Ts (M := M) Z.Sent T₀ β → tr.TrueU β) (heps : tr.TrueU eps)
    (hZQ : ∀ q, A.Q q → Z.Deriv ZFC (iAZ.i q))
    (con pen : Z.Sent)
    (hcon : Z.Deriv (fun β => ZFC β ∨ β = con) (iAZ.i (G₀ A (Tplus iAZ hB2 eps hf T₀))))
    (hpen : Z.Deriv (fun β => ZFC β ∨ β = eps ∨ β = pen) con) :
    ¬ Ts (M := M) Z.Sent T₀ pen := by
  intro h3
  -- the first four paragraphs of the proof: `(T₀⁺)^s = 𝓗 + ε` is not `1`-consistent
  refine penrose_family iAZ hB2 eps hf ZFC T₀ hcl hZFC con pen hcon hpen h3 ?_
  -- the last paragraph: `𝓗 + ε` is `1`-consistent, by Lemma A.2
  have hE : Ts (M := M) A.Sent (Tplus iAZ hB2 eps hf T₀) =
      fun b => A.BoolComb 2 b ∧ Ts (M := M) Z.Sent T₀ (Z.imp eps (iAZ.i b)) :=
    funext fun b => propext (Tplus_Ts iAZ hB2 eps hf T₀ b)
  rw [hE]
  exact plus_oneConsistent iAZ tr ZFC _ eps hcl hZFC hsound heps hZQ

end Corollary

/-! ### Lemma A.5 -/

section Lemma

variable (iAZ : Translation A.toLanguage Z) (hB2 : CompSet M (A.BoolComb 2))
  (hi : @CompT M {b // A.BoolComb 2 b} Z.Sent (Enc.restrict (A.BoolComb 2) hB2) Z.enc
    (fun σ => iAZ.i σ.1))

include hi

/-- Lemma A.5 (`lemma_truearithmetic`): no machine stably enumerates a set `F` of sentences of `𝓩`
with `a* ∈ F` iff `ℕ ⊨ a`.  `hi`: `a ↦ a*` is computable on `Σ̂₂`.  `hQ`: the axioms of `Q` are
true.  The proof applies Corollary 5.20 to the reading `{(a, a*)}`: the set `{a | a* ∈ F}` of true
sentences is deductively closed and `1`-consistent, and contains the true sentence `𝒢 (T)`. -/
theorem not_stablyEnum_of_arithFull (hQ : ∀ q, A.Q q → A.TrueN q) (T₀ : M.Code)
    (h : ∀ a, Ts (M := M) Z.Sent T₀ (iAZ.i a) ↔ A.TrueN a) : False := by
  have hR := isReadingOn_graph (fun a => iAZ.i a) hB2 hi
  have hA : ∀ a, Asserted (fun (a : A.Sent) (α : Z.Sent) => iAZ.i a = α)
      (Ts (M := M) Z.Sent T₀) a ↔ A.TrueN a := by
    intro a
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact (h a).1 hα
    · exact fun ha => ⟨_, (h a).2 ha, rfl⟩
  have hcl : A.toLanguage.Closed (Asserted (fun (a : A.Sent) (α : Z.Sent) => iAZ.i a = α)
      (Ts (M := M) Z.Sent T₀)) :=
    fun a hd => (hA a).2 (A.sound _ a (fun β hβ => (hA β).1 hβ) hd)
  have h1 : A.OneConsistent (Asserted (fun (a : A.Sent) (α : Z.Sent) => iAZ.i a = α)
      (Ts (M := M) Z.Sent T₀)) :=
    A.oneConsistent_of_true (fun q hq => A.deriv_of_mem ((hA q).2 (hQ q hq)))
      (fun a ha => (hA a).1 ha)
  obtain ⟨hnot, -, htrue⟩ := reading_first (fun _ hb => hb) (Shadow_Ts hB2 hR T₀) hcl
  exact hnot h1 ((hA _).2 (htrue h1))

end Lemma

/-! ### The theories `𝓗_S` and `𝓗_ℕ` -/

section Theories

variable (iAZ : Translation A.toLanguage Z) (ZFC : Z.Sent → Prop)

/-- `𝓗_S`: the deductive closure of `ZFC ∪ {a* | a ∈ S}` (Example A.9). -/
def HS (S : A.Sent → Prop) : Z.Sent → Prop :=
  Z.closure (fun β => ZFC β ∨ ∃ a, S a ∧ iAZ.i a = β)

/-- `𝓗_ℕ`: the deductive closure of `ZFC ∪ {a* | ℕ ⊨ a}`, that is `ZFC` with true arithmetic. -/
def HN : Z.Sent → Prop := HS iAZ ZFC A.TrueN

theorem HS_closed (S : A.Sent → Prop) : Z.Closed (HS iAZ ZFC S) := Z.closed_closure _

theorem HS_ZFC (S : A.Sent → Prop) : ∀ β, ZFC β → HS iAZ ZFC S β :=
  fun _ hβ => Z.deriv_of_mem (Or.inl hβ)

theorem HS_star {S : A.Sent → Prop} {a : A.Sent} (ha : S a) : HS iAZ ZFC S (iAZ.i a) :=
  Z.deriv_of_mem (Or.inr ⟨a, ha, rfl⟩)

/-- `𝓗_S` is sound, for a set `S` of true sentences of arithmetic, when `ZFC` is true. -/
theorem HS_sound (tr : Truth iAZ) (hZ : ∀ β, ZFC β → tr.TrueU β) {S : A.Sent → Prop}
    (hS : ∀ a, S a → A.TrueN a) : ∀ β, HS iAZ ZFC S β → tr.TrueU β := by
  intro β hβ
  refine tr.sound _ β (fun γ hγ => ?_) hβ
  rcases hγ with hγ | ⟨a, ha, rfl⟩
  · exact hZ γ hγ
  · exact (tr.star a).2 (hS a ha)

/-- `𝓗_ℕ` is arithmetically full (Example A.8): `a* ∈ 𝓗_ℕ` iff `ℕ ⊨ a`. -/
theorem HN_arithFull (tr : Truth iAZ) (hZ : ∀ β, ZFC β → tr.TrueU β) (a : A.Sent) :
    HN iAZ ZFC (iAZ.i a) ↔ A.TrueN a :=
  ⟨fun h => (tr.star a).1 (HS_sound iAZ ZFC tr hZ (fun _ h => h) _ h), fun h => HS_star iAZ ZFC h⟩

variable (hB2 : CompSet M (A.BoolComb 2))
  (hi : @CompT M {b // A.BoolComb 2 b} Z.Sent (Enc.restrict (A.BoolComb 2) hB2) Z.enc
    (fun σ => iAZ.i σ.1))

include hi

/-- Example A.7: `𝓗_ℕ` is not stably c.e. -/
theorem HN_not_stablyEnum (tr : Truth iAZ) (hZ : ∀ β, ZFC β → tr.TrueU β)
    (hQ : ∀ q, A.Q q → A.TrueN q) (T₀ : M.Code) :
    ¬ ∀ β, Ts (M := M) Z.Sent T₀ β ↔ HN iAZ ZFC β := fun h =>
  not_stablyEnum_of_arithFull iAZ hB2 hi hQ T₀
    fun a => (h _).trans (HN_arithFull iAZ ZFC tr hZ a)

/-- Example A.7: the set of all true sentences of `𝓩` is not stably c.e. -/
theorem trueU_not_stablyEnum (tr : Truth iAZ) (hQ : ∀ q, A.Q q → A.TrueN q) (T₀ : M.Code) :
    ¬ ∀ β, Ts (M := M) Z.Sent T₀ β ↔ tr.TrueU β := fun h =>
  not_stablyEnum_of_arithFull iAZ hB2 hi hQ T₀ fun a => (h _).trans (tr.star a)

omit hi

/-- Example A.8: `𝓗_ℕ` contains the sentence of axiom (3).  `a` stands for the sentence `A` of
arithmetic of the example.  It is true, and `h` says that `ZFC ∪ {A*} ⊢ pen`; in the manuscript
`ZFC` proves that the sentence of axiom (3) is equivalent to `A*`. -/
theorem pen_mem_HN {a : A.Sent} (ha : A.TrueN a) {pen : Z.Sent}
    (h : Z.Deriv (Z.ext ZFC (iAZ.i a)) pen) : HN iAZ ZFC pen := by
  refine Z.deriv_cut (fun β hβ => ?_) h
  rcases hβ with hβ | rfl
  · exact Z.deriv_of_mem (Or.inl hβ)
  · exact Z.deriv_of_mem (Or.inr ⟨a, ha, rfl⟩)

/-- Example A.9: a deductively closed set `F` of sentences of `𝓩` is arithmetically full, that
is contains `ZFC` and has `a* ∈ F` iff `ℕ ⊨ a`, iff it is consistent and contains `𝓗_ℕ`.  So the
family of Example A.8 consists of the deductive closure of `ZFC` and of the consistent,
deductively closed theories which contain `𝓗_ℕ`. -/
theorem arithFull_iff (F : Z.Sent → Prop) (hF : Z.Closed F) :
    ((∀ β, ZFC β → F β) ∧ ∀ a, F (iAZ.i a) ↔ A.TrueN a) ↔
      (Z.Consistent F ∧ ∀ β, HN iAZ ZFC β → F β) := by
  constructor
  · rintro ⟨hZ, h⟩
    refine ⟨?_, fun β hβ => hF β (Z.deriv_mono (fun γ hγ => ?_) hβ)⟩
    · -- the translation of a false sentence is not in `F`
      obtain ⟨α, -, hα⟩ := A.exists_true_delta0
      exact ⟨iAZ.i (A.neg α), fun hd => (A.trueN_neg α).1 ((h _).1 (hF _ hd)) hα⟩
    · rcases hγ with hγ | ⟨a, ha, rfl⟩
      · exact hZ γ hγ
      · exact (h a).2 ha
  · rintro ⟨hc, hH⟩
    refine ⟨fun β hβ => hH β (HS_ZFC iAZ ZFC _ β hβ),
      fun a => ⟨fun ha => ?_, fun ha => hH _ (HS_star iAZ ZFC ha)⟩⟩
    -- if `a` is false then `(¬a)* = ¬(a*)` is in `F`, and `F` is inconsistent
    refine Classical.byContradiction fun hna => ?_
    have h1 : F (iAZ.i (A.neg a)) := hH _ (HS_star iAZ ZFC ((A.trueN_neg a).2 hna))
    rw [iAZ.map_neg] at h1
    exact Z.not_consistent_of_deriv_neg (Z.deriv_of_mem ha) (Z.deriv_of_mem h1) hc

/-- Example A.9: a member `𝓗_S` of its family, `S` a set of true sentences of arithmetic, has
`a* ∈ 𝓗_S` iff `ℕ ⊨ a` only if it is `𝓗_ℕ`.  So the families of Examples A.8 and A.9 have exactly
two common members: `𝓗_∅`, the deductive closure of `ZFC`, and `𝓗_ℕ`. -/
theorem HS_arithFull_iff (tr : Truth iAZ) (hZ : ∀ β, ZFC β → tr.TrueU β) {S : A.Sent → Prop}
    (hS : ∀ a, S a → A.TrueN a) :
    (∀ a, HS iAZ ZFC S (iAZ.i a) ↔ A.TrueN a) ↔ ∀ β, HS iAZ ZFC S β ↔ HN iAZ ZFC β := by
  constructor
  · intro h β
    constructor
    · intro hβ
      refine Z.deriv_mono (fun γ hγ => ?_) hβ
      rcases hγ with hγ | ⟨a, ha, rfl⟩
      · exact Or.inl hγ
      · exact Or.inr ⟨a, hS a ha, rfl⟩
    · intro hβ
      refine HS_closed iAZ ZFC S β (Z.deriv_mono (fun γ hγ => ?_) hβ)
      rcases hγ with hγ | ⟨a, ha, rfl⟩
      · exact HS_ZFC iAZ ZFC S γ hγ
      · exact (h a).2 ha
  · intro h a
    exact (h _).trans (HN_arithFull iAZ ZFC tr hZ a)

/-- A finite list of sentences of `ZFC ∪ {a* | a ∈ S}` lies in `ZFC ∪ {a* | a ∈ m}` for a finite
list `m` of elements of `S`. -/
theorem exists_list_of_mem (S : A.Sent → Prop) (l : List Z.Sent)
    (hl : ∀ β, β ∈ l → ZFC β ∨ ∃ a, S a ∧ iAZ.i a = β) :
    ∃ m : List A.Sent, (∀ a, a ∈ m → S a) ∧
      ∀ β, β ∈ l → ZFC β ∨ ∃ a, a ∈ m ∧ iAZ.i a = β := by
  induction l with
  | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | cons γ l ih =>
    obtain ⟨m, hm, hml⟩ := ih fun β hβ => hl β (List.mem_cons_of_mem _ hβ)
    rcases hl γ (List.mem_cons_self) with hγ | ⟨a, ha, rfl⟩
    · refine ⟨m, hm, fun β hβ => ?_⟩
      rcases List.mem_cons.1 hβ with rfl | hβ
      · exact Or.inl hγ
      · exact hml β hβ
    · refine ⟨a :: m, fun b hb => ?_, fun β hβ => ?_⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ha
        · exact hm b hb
      · rcases List.mem_cons.1 hβ with rfl | hβ
        · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
        · rcases hml β hβ with h | ⟨b, hb, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

/-- Example A.9, the compactness step: a sentence of `𝓗_S` is in `𝓗_m` for a finite list `m` of
elements of `S`. -/
theorem HS_compact {S : A.Sent → Prop} {z : Z.Sent} (h : HS iAZ ZFC S z) :
    ∃ m : List A.Sent, (∀ a, a ∈ m → S a) ∧ HS iAZ ZFC (fun a => a ∈ m) z := by
  obtain ⟨l, hl, hd⟩ := Z.deriv_compact h
  obtain ⟨m, hm, hml⟩ := exists_list_of_mem iAZ ZFC S l hl
  exact ⟨m, hm, Z.deriv_mono hml hd⟩

/-- Example A.9: no member `𝓗_S` of the family, `S` a set of true sentences of arithmetic,
contains `pen`, the sentence of axiom (3).  `hmach`: each member `𝓗_m`, `m` a finite list of
elements of `S`, is stably enumerated by a machine `T₀`, and satisfies the hypotheses of
Theorem A.3 (`corollary_penrose`) for this machine: `ε_{T₀}` is true, as `𝓗_m` is a member of
the family, and the two hypotheses of `ZFC`-provability of `penrose_family` hold. -/
theorem no_penrose_member (tr : Truth iAZ) (hZ : ∀ β, ZFC β → tr.TrueU β)
    (hZQ : ∀ q, A.Q q → Z.Deriv ZFC (iAZ.i q))
    {S : A.Sent → Prop} (hS : ∀ a, S a → A.TrueN a) (pen : Z.Sent)
    (hmach : ∀ m : List A.Sent, (∀ a, a ∈ m → S a) →
      ∃ (T₀ : M.Code) (eps con : Z.Sent)
        (hf : @CompT M {b // A.BoolComb 2 b} Z.Sent (Enc.restrict (A.BoolComb 2) hB2) Z.enc
          (fun σ => Z.imp eps (iAZ.i σ.1))),
        (∀ β, Ts (M := M) Z.Sent T₀ β ↔ HS iAZ ZFC (fun a => a ∈ m) β) ∧ tr.TrueU eps ∧
        Z.Deriv (fun β => ZFC β ∨ β = con) (iAZ.i (G₀ A (Tplus iAZ hB2 eps hf T₀))) ∧
        Z.Deriv (fun β => ZFC β ∨ β = eps ∨ β = pen) con) :
    ¬ HS iAZ ZFC S pen := by
  intro h
  obtain ⟨m, hm, hpm⟩ := HS_compact iAZ ZFC h
  obtain ⟨T₀, eps, con, hf, hT₀, heps, hcon, hpen⟩ := hmach m hm
  refine corollary_penrose iAZ hB2 eps hf tr ZFC T₀ (fun α hα => ?_) (fun β hβ => ?_)
    (fun β hβ => ?_) heps hZQ con pen hcon hpen ((hT₀ pen).2 hpm)
  · -- `T₀^s = 𝓗_m` is deductively closed
    refine (hT₀ α).2 (HS_closed iAZ ZFC _ α (Z.deriv_mono (fun β hβ => (hT₀ β).1 hβ) hα))
  · exact (hT₀ β).2 (HS_ZFC iAZ ZFC _ β hβ)
  · exact HS_sound iAZ ZFC tr hZ (fun a ha => hS a (hm a ha)) β ((hT₀ β).1 hβ)

/-- Example A.9, its last remark: if the sentence of axiom (3) is true, then the deductive closure of
`ZFC` with this sentence is not a member of the family.  `T₀` stably enumerates this theory, and
`eps` stands for `ε_{T₀}`: `T₀` stably enumerates some member of the family.  The conclusion says
that `ε_{T₀}` is false.  The other hypotheses are those of Theorem A.3 (`corollary_penrose`). -/
theorem closure_pen_not_member (tr : Truth iAZ) (hZ : ∀ β, ZFC β → tr.TrueU β)
    (hZQ : ∀ q, A.Q q → Z.Deriv ZFC (iAZ.i q)) (pen : Z.Sent) (hpt : tr.TrueU pen)
    (T₀ : M.Code) (hT₀ : ∀ β, Ts (M := M) Z.Sent T₀ β ↔ Z.Deriv (Z.ext ZFC pen) β)
    (eps con : Z.Sent)
    (hf : @CompT M {b // A.BoolComb 2 b} Z.Sent (Enc.restrict (A.BoolComb 2) hB2) Z.enc
      (fun σ => Z.imp eps (iAZ.i σ.1)))
    (hcon : Z.Deriv (fun β => ZFC β ∨ β = con) (iAZ.i (G₀ A (Tplus iAZ hB2 eps hf T₀))))
    (hpen : Z.Deriv (fun β => ZFC β ∨ β = eps ∨ β = pen) con) :
    ¬ tr.TrueU eps := by
  intro heps
  refine corollary_penrose iAZ hB2 eps hf tr ZFC T₀ (fun α hα => ?_) (fun β hβ => ?_)
    (fun β hβ => ?_) heps hZQ con pen hcon hpen ((hT₀ pen).2 (Z.deriv_of_mem (Or.inr rfl)))
  · exact (hT₀ α).2 (Z.deriv_cut (fun β hβ => (hT₀ β).1 hβ) hα)
  · exact (hT₀ β).2 (Z.deriv_of_mem (Or.inl hβ))
  · refine tr.sound _ β (fun γ hγ => ?_) ((hT₀ β).1 hβ)
    rcases hγ with hγ | rfl
    · exact hZ γ hγ
    · exact hpt

end Theories

end Stable
