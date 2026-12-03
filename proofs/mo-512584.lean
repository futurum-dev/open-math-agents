import OMAStatements.S_mo_512584
import Mathlib

/-!
Disproof of the statement of mo-512584.

Counterexample. `A` is the two-element chain `0 < 1` (`Fin 2`), `C` is the disjoint union of the chain `ℕ` and one
extra point `m`, incomparable with everything (`ℕ ⊕ Unit` with the disjoint-sum order); both are posets, seen as
categories. `F(0, m) = m`, `F(0, n) = 0`, `F(1, m) = m`, `F(1, n) = n + 1`. An algebra of the global endofunctor is a
monotone `G : A → C` with `F(a, G a) ≤ G a`; `F(1, -)` has the single prefixed point `m`, and `G 0 ≤ G 1 = m` forces
`G 0 = m`, so the constant functor at `m` is the only global algebra and it is initial. Its restriction to the
parameter `0` is the `F(0, -)`-algebra `m`, which is not initial: `0 : ℕ` is another `F(0, -)`-algebra and there is
no morphism `m ⟶ 0`.
-/

namespace OMA.D512584

open CategoryTheory OMA.S_mo_512584

abbrev A : Type := Fin 2
/-- `ℕ ⊕ Unit` with the disjoint-sum order (a plain `def`, so that only the order is visible). -/
def C : Type := ℕ ⊕ Unit

instance : Preorder C := inferInstanceAs (Preorder (ℕ ⊕ Unit))

/-- The extra point. -/
def m : C := Sum.inr ()

/-- The copy of `ℕ`. -/
def nat (n : ℕ) : C := Sum.inl n

theorem not_m_le_nat (n : ℕ) : ¬ (m ≤ nat n) := by
  intro h
  cases h

theorem le_m {x : C} (h : x ≤ m) : x = m := by
  cases h
  rfl

/-- The object map of the bifunctor. -/
def fo : A × C → C
  | (_, Sum.inr _) => Sum.inr ()
  | (a, Sum.inl n) => if a = 0 then Sum.inl 0 else Sum.inl (n + 1)

theorem fo_mono {p q : A × C} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) : fo p ≤ fo q := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  cases h2 with
  | inr h => exact le_refl _
  | inl h =>
    rename_i n k
    change (if a = 0 then (Sum.inl 0 : ℕ ⊕ Unit) else Sum.inl (n + 1)) ≤
      (if b = 0 then (Sum.inl 0 : ℕ ⊕ Unit) else Sum.inl (k + 1))
    change a ≤ b at h1
    fin_cases a <;> fin_cases b <;> simp_all

theorem fo_m (a : A) : fo (a, m) = m := rfl

/-- `m` is the only prefixed point of `F(1, -)`. -/
theorem eq_m_of_fo_one_le {x : C} (h : fo (1, x) ≤ x) : x = m := by
  cases x with
  | inl n =>
    change (Sum.inl (n + 1) : ℕ ⊕ Unit) ≤ Sum.inl n at h
    rw [Sum.inl_le_inl_iff] at h
    omega
  | inr u => rfl

/-- The bifunctor `F`. -/
def F : A × C ⥤ C where
  obj := fo
  map {p q} f := homOfLE (fo_mono (leOfHom f.1) (leOfHom f.2))

end OMA.D512584

open CategoryTheory OMA.S_mo_512584 OMA.D512584 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  -- the global algebra: the constant functor at `m`
  let M : Endofunctor.Algebra (globalEndofunctor F) :=
    { a := (Functor.const A).obj m
      str := { app := fun a => homOfLE (le_of_eq (fo_m a))
               naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  have key : ∀ (N : Endofunctor.Algebra (globalEndofunctor F)) (a : A), N.a.obj a = m := by
    intro N a
    have h1 : N.a.obj 1 = m := eq_m_of_fo_one_le (leOfHom (N.str.app 1))
    have ha : a ≤ 1 := Fin.le_last a
    have h2 : N.a.obj a ≤ N.a.obj 1 := leOfHom (N.a.map (homOfLE ha))
    rw [h1] at h2
    exact le_m h2
  have hinit : Nonempty (Limits.IsInitial M) := by
    refine ⟨Limits.IsInitial.ofUniqueHom (fun N =>
      { f := { app := fun a => homOfLE (le_of_eq (key N a).symm)
               naturality := fun _ _ _ => Subsingleton.elim _ _ }
        h := by
          apply NatTrans.ext
          funext a
          exact Subsingleton.elim _ _ }) ?_⟩
    intro N g
    apply Endofunctor.Algebra.Hom.ext
    apply NatTrans.ext
    funext a
    exact Subsingleton.elim _ _
  obtain ⟨hI⟩ := (h A C F M).mp hinit 0
  let N0 : Endofunctor.Algebra (pointwiseEndofunctor F 0) :=
    { a := nat 0, str := homOfLE (le_refl (nat 0)) }
  exact not_m_le_nat 0 (leOfHom (hI.to N0).f)
