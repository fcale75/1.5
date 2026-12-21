import ACSP.SphericalIdele
import ACSP.TameClassTest

/-! # The central character at a split factor in arbitrary field coordinates -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates
noncomputable section
variable {P Q D : Type} [Field P] [Field Q] [Ring D] [StarRing D] [Algebra Q D]

theorem chart_scalar_field (j : P ≃+* Q) (e : GL (Fin 2) P ≃* Dˣ)
    (norm : ∀ g, (e g).val * star (e g).val = algebraMap Q D (j g.val.det))
    (tr : ∀ x : D, ∃ t : Q, x + star x = algebraMap Q D t) (u : Pˣ) :
    (e (GeneralLinearGroup.scalar (Fin 2) u)).val = algebraMap Q D (j u.val) := by
  let g := dilation u * interchange P
  have mat : g.val = !![0,u.val;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g,dilation,Sp.Line.scale,interchange,Matrix.mul_apply,Fin.sum_univ_two]
  have sq : g*g = GeneralLinearGroup.scalar (Fin 2) u := by
    apply Units.ext
    rw [Units.val_mul,mat,GeneralLinearGroup.coe_scalar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  have nc : g * upperOne P ≠ upperOne P * g := by
    intro h
    have c := congrArg (fun m : GL (Fin 2) P => m.val 0 0) h
    simp [Units.val_mul,mat,upperOne,Matrix.mul_apply,Fin.sum_univ_two] at c
  have neq : (e g).val * (e (upperOne P)).val ≠ (e (upperOne P)).val * (e g).val := by
    intro h
    apply nc
    apply e.injective
    rw [map_mul e g (upperOne P),map_mul e (upperOne P) g]
    exact Units.ext h
  have comm : Commute ((e g).val * (e g).val) (e (upperOne P)).val := by
    rw [← Units.val_mul,← map_mul,sq]
    exact congrArg Units.val ((central_scalar u (upperOne P)).map e).eq
  have h := square_central neq comm (norm g) (tr _)
  rw [← Units.val_mul,← map_mul,sq,mat,det_fin_two] at h
  simpa using h

end
end ACSP.ClassSet.Neighbor


namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    (e : PadicAlgCl 2 ≃+* ℂ)
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    {K : Type} [Field K] [TopologicalSpace K] (r : Split Z.norms K)
local notation "nrZ" => J.points.scalar.comp Z.norms.ν

attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

theorem Split.chart_centre (u : Kˣ) :
    r.chart (GeneralLinearGroup.scalar (Fin 2) u) = J.scalar r.v (Units.map r.field.toMonoidHom u) := by
  apply (J.model r.v).injective
  rw [J.scalar_apply]
  apply Units.ext
  let i := r.chart.toMulEquiv.trans (J.model r.v).toMulEquiv
  refine chart_scalar_field r.field i ?_ ?_ u
  · intro g
    have eq := (J.norm r.v (r.chart g)).symm
    rw [r.det] at eq
    exact eq
  intro x
  exact ⟨_,QuaternionAlgebra.self_add_star' x⟩

theorem Split.central_norm (g : GL (Fin 2) K) :
    (nrZ) (r.factor.incl g) = r.factor.incl
      (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g)) := by
  let d := Units.map r.field.toMonoidHom (GeneralLinearGroup.det g)
  change J.points.scalar ((N).ν (r.factor.incl g)) =
    (L.factor r.v).incl (r.chart (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g)))
  rw [Split.chart_centre J r]
  apply RestrictedProduct.ext
  intro w
  change J.scalar w (component w ((N).ν (r.factor.incl g))) =
    (L.factor w).proj ((L.factor r.v).incl (J.scalar r.v d))
  rw [Norms.at_place]
  change J.scalar w ((N).n w ((L.factor w).proj ((L.factor r.v).incl (r.chart g)))) = _
  by_cases eq : w = r.v
  · subst w
    rw [(L.factor r.v).left,(L.factor r.v).left]
    exact congrArg (J.scalar r.v) (Units.ext (r.det g))
  rw [L.disjoint eq,L.disjoint eq,map_one,map_one]

end
end ACSP.LocalGroups
