import ACSP.RelativeSplit

/-!
# The split quadratic algebra with its involution

Order the two extensions as σ and σ ∘ τ. In these coordinates the
extended involution 1 ⊗ τ exchanges the two copies of the local field.
-/
namespace ACSP.Auxiliary
open TensorProduct

noncomputable def twoCoordinates {I : Type*} (P : Type*) [Field P] {i j : I}
    (ne : i ≠ j) (all : ∀ l, l = i ∨ l = j) : (I → P) ≃ₐ[P] P × P := by
  classical
  let e := Pi.evalAlgHom P (fun _ : I => P)
  refine AlgEquiv.ofBijective ((e i).prod (e j)) ⟨?_,?_⟩
  · intro f g h
    funext l
    rcases all l with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  rintro ⟨a,b⟩
  refine ⟨fun k => if k = i then a else b,?_⟩
  change ((if i = i then a else b),(if j = i then a else b)) = (a,b)
  rw [ite_eq_left rfl,ite_eq_right ne.symm]

variable {F K : Type*} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {t : ℕ} [Fact t.Prime] [Algebra F ℚ_[t]]

theorem SplitAt.quadratic (s : SplitAt K t) (τ : K ≃ₐ[F] K) (ne : τ ≠ 1) :
    ∃ (σ : K →ₐ[F] ℚ_[t]) (e : ℚ_[t] ⊗[F] K ≃ₐ[ℚ_[t]] ℚ_[t] × ℚ_[t]),
      (∀ a x, e (a ⊗ₜ[F] x) = (a * σ x,a * σ (τ x))) ∧
      ∀ z, e (Algebra.TensorProduct.map (AlgHom.id ℚ_[t] ℚ_[t]) τ.toAlgHom z) = (e z).swap := by
  obtain ⟨σ,diff,all⟩ := s.two_extensions τ ne
  let l := AlgEquiv.ofBijective _ (evaluation_bijective F K ℚ_[t] s.relative_count)
  let e := l.trans (twoCoordinates ℚ_[t] diff all)
  have ev (a : ℚ_[t]) (x : K) : e (a ⊗ₜ[F] x) = (a * σ x,a * σ (τ x)) := rfl
  refine ⟨σ,e,ev,fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,Prod.swap_add]
  | tmul a x =>
    rw [Algebra.TensorProduct.map_tmul,ev,ev]
    change (a * σ (τ x),a * σ (τ (τ x))) = (a * σ (τ x),a * σ x)
    rw [square_conjugation τ ne]

end ACSP.Auxiliary
