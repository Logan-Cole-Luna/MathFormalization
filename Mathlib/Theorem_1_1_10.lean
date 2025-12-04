/-!
# Theorem 1.1.10: Isomorphic Structures are Elementarily Equivalent

This file formalizes Theorem 1.1.10 from model theory:
If j : M → N is an isomorphism, then M ≡ N (elementarily equivalent).

The proof proceeds by induction on formulas, showing that
M ⊨ φ(a₁,...,aₙ) iff N ⊨ φ(j(a₁),...,j(aₙ)) for all formulas φ.
-/

/-- A simplified language structure for first-order logic. -/
structure Language where
  /-- Function symbols with their arity. -/
  functions : Type
  /-- Relation symbols with their arity. -/
  relations : Type
  /-- Arity of function symbols. -/
  funArity : functions → Nat
  /-- Arity of relation symbols. -/
  relArity : relations → Nat

/-- Terms in a first-order language. For simplicity, we don't include constant symbols separately. -/
inductive Term (L : Language) (α : Type) : Type where
  | var : α → Term L α
  | func : (f : L.functions) → (Fin (L.funArity f) → Term L α) → Term L α

/-- Formulas in a first-order language indexed by their free variable type. -/
inductive Formula (L : Language) : Type → Type 1 where
  | falsum {α : Type} : Formula L α
  | eq {α : Type} : Term L α → Term L α → Formula L α
  | rel {α : Type} : (R : L.relations) → (Fin (L.relArity R) → Term L α) → Formula L α
  | neg {α : Type} : Formula L α → Formula L α
  | imp {α : Type} : Formula L α → Formula L α → Formula L α
  | conj {α : Type} : Formula L α → Formula L α → Formula L α
  | all {α : Type} : Formula L (Option α) → Formula L α
  | ex {α : Type} : Formula L (Option α) → Formula L α

/-- An L-structure interprets the language L in a domain M. -/
structure Structure (L : Language) (M : Type) where
  /-- Interpretation of function symbols. -/
  funMap : (f : L.functions) → (Fin (L.funArity f) → M) → M
  /-- Interpretation of relation symbols. -/
  relMap : (R : L.relations) → (Fin (L.relArity R) → M) → Prop

variable {L : Language} {M N : Type}

/-- An isomorphism between L-structures. -/
structure Isomorphism (S : Structure L M) (T : Structure L N) where
  /-- The bijection between domains. -/
  toFun : M → N
  /-- The function is injective. -/
  injective : Function.Injective toFun
  /-- The function is surjective. -/
  surjective : Function.Surjective toFun
  /-- Functions are preserved. -/
  map_fun : ∀ (f : L.functions) (args : Fin (L.funArity f) → M),
    toFun (S.funMap f args) = T.funMap f (toFun ∘ args)
  /-- Relations are preserved. -/
  map_rel : ∀ (R : L.relations) (args : Fin (L.relArity R) → M),
    S.relMap R args ↔ T.relMap R (toFun ∘ args)

/-- Realize a term in a structure. -/
def Term.realize {L : Language} {M α : Type} [Inhabited M] (S : Structure L M) :
    Term L α → (α → M) → M
  | Term.var i, v => v i
  | Term.func f ts, v =>
      S.funMap f (fun i => (ts i).realize S v)

/-- Realize a formula in a structure. -/
def Formula.realize {L : Language} {M : Type} [Inhabited M] (S : Structure L M) :
    {α : Type} → Formula L α → (α → M) → Prop
  | _, .falsum, _ => False
  | _, .eq t₁ t₂, v => t₁.realize S v = t₂.realize S v
  | _, .rel R ts, v => S.relMap R (fun i => (ts i).realize S v)
  | _, .neg φ, v => ¬(φ.realize S v)
  | _, .imp φ ψ, v => φ.realize S v → ψ.realize S v
  | _, .conj φ ψ, v => φ.realize S v ∧ ψ.realize S v
  | _, .all φ, v => ∀ m : M, φ.realize S (fun o => o.elim m v)
  | _, .ex φ, v => ∃ m : M, φ.realize S (fun o => o.elim m v)

/-- **Theorem 1.1.10 - Part 1: Terms behave well under isomorphism.** -/
theorem term_realize_equiv
    {L : Language} {M N : Type} [Inhabited M] [Inhabited N]
    {S : Structure L M} {T : Structure L N}
    (j : Isomorphism S T) {α : Type} (t : Term L α) (v : α → M) :
      j.toFun (t.realize S v) = t.realize T (j.toFun ∘ v) := by
  induction t with
  | var i =>
    rfl
  | func f ts ih =>
    simp only [Term.realize]
    rw [j.map_fun]
    congr
    funext i
    exact ih i

/-- **Theorem 1.1.10 - Part 2: Formulas behave well under isomorphism.** -/
theorem formula_realize_equiv
    {L : Language} {M N : Type} [Inhabited M] [Inhabited N]
    {S : Structure L M} {T : Structure L N}
    (j : Isomorphism S T) {α : Type} (φ : Formula L α) (v : α → M) :
      φ.realize S v ↔ φ.realize T (j.toFun ∘ v) := by
  induction φ with
  | falsum =>
    simp [Formula.realize]
  | eq t₁ t₂ =>
    simp only [Formula.realize]
    constructor
    · intro h
      rw [← term_realize_equiv j t₁ v, ← term_realize_equiv j t₂ v, h]
    · intro h
      apply j.injective
      rw [term_realize_equiv j t₁ v, term_realize_equiv j t₂ v]
      exact h
  | rel R ts =>
    simp only [Formula.realize]
    rw [j.map_rel]
    apply Iff.of_eq
    congr
    funext i
    exact term_realize_equiv j (ts i) v
  | neg φ ih =>
    simp only [Formula.realize]
    exact not_congr (ih v)
  | imp φ ψ ih_φ ih_ψ =>
    simp only [Formula.realize]
    exact imp_congr (ih_φ v) (ih_ψ v)
  | conj φ ψ ih_φ ih_ψ =>
    simp only [Formula.realize]
    exact and_congr (ih_φ v) (ih_ψ v)
  | @all β φ ih =>
    simp only [Formula.realize]
    constructor
    · intro h n
      obtain ⟨m, hm⟩ := j.surjective n
      rw [← hm]
      have comp_eq : (j.toFun ∘ fun o : Option β => o.elim m v) = fun o => o.elim (j.toFun m) (j.toFun ∘ v) := by
        funext o; cases o <;> rfl
      rw [← comp_eq]
      exact (ih _).mp (h m)
    · intro h m
      have comp_eq : (j.toFun ∘ fun o : Option β => o.elim m v) = fun o => o.elim (j.toFun m) (j.toFun ∘ v) := by
        funext o; cases o <;> rfl
      apply (ih _).mpr
      rw [comp_eq]
      exact h (j.toFun m)
  | @ex β φ ih =>
    simp only [Formula.realize]
    constructor
    · intro ⟨m, hm⟩
      refine ⟨j.toFun m, ?_⟩
      have comp_eq : (j.toFun ∘ fun o : Option β => o.elim m v) = fun o => o.elim (j.toFun m) (j.toFun ∘ v) := by
        funext o; cases o <;> rfl
      rw [← comp_eq]
      exact (ih _).mp hm
    · intro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := j.surjective n
      refine ⟨m, ?_⟩
      rw [← hm] at hn
      have comp_eq : (j.toFun ∘ fun o : Option β => o.elim m v) = fun o => o.elim (j.toFun m) (j.toFun ∘ v) := by
        funext o; cases o <;> rfl
      apply (ih _).mpr
      rw [comp_eq]
      exact hn

/-- A sentence is a formula with no free variables. -/
def Sentence (L : Language) := Formula L Empty

/-- Two structures are elementarily equivalent if they satisfy the same sentences. -/
def elementarilyEquivalent {L : Language} {M N : Type} [Inhabited M] [Inhabited N]
    (S : Structure L M) (T : Structure L N) : Prop :=
  ∀ (φ : Sentence L), φ.realize S Empty.elim ↔ φ.realize T Empty.elim

/-- **Theorem 1.1.10: Isomorphic structures are elementarily equivalent.** -/
theorem elementarilyEquivalent_of_isomorphism
    {L : Language} {M N : Type} [Inhabited M] [Inhabited N]
    {S : Structure L M} {T : Structure L N}
    (j : Isomorphism S T) :
    elementarilyEquivalent S T := by
  intro φ
  have h := formula_realize_equiv j φ Empty.elim
  rw [h]
  have : (j.toFun ∘ Empty.elim) = Empty.elim := by
    funext x
    exact Empty.elim x
  rw [this]
