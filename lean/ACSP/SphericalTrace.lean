import ACSP.SphericalLines

/-! # The spherical operator acts by the sum of the two Frobenius parameters -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P κ A : Type} [Field P] [Field κ] {O : Subring P}
    [Group A] [TopologicalSpace A] {U : Subgroup A} (q : HeckePlace U)
    (r : O →+* κ) {π : Pˣ} (int : π.val ∈ O)
    (red : ∀ x : O, π.inv * x.val ∈ O ↔ r x = 0)
    (i : GL (Fin 2) P →* A) (level : ∀ g, i g ∈ U ↔ integralGL O g)
    (direction : q.element = i (dilation π))
    (full : ∀ u : U, ∃ g, q.v.incl (q.v.proj u.val) = i g)

variable [IsTopologicalGroup A] {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    {σ : A →* X ≃ₗ[k] X}
variable (T : BorelTest i σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (split : ∀ g : A, ∃ m : GL (Fin 2) P, ∃ a : A,
      g = i m * a ∧ ∀ h, Commute a (i h))

omit [Field κ] [IsTopologicalGroup A] [TopologicalSpace A] in
theorem evaluate_lines [Fintype κ] (b : κ → O) (π : Pˣ)
    {x : X} (hx : σ (i (interchange P)) x = x) :
    T.f (∑ t : Option κ, σ (i (rep b t * dilation π)) x) =
      ((Nat.card κ : k) * (T.α π).val + (T.β π).val) * T.f x := by
  have aff (t : κ) :
      T.f (σ (i (rep b (some t) * dilation π)) x) = (T.α π).val * T.f x := by
    rw [T.upper _ π 1,map_one,Units.val_one,mul_one] <;>
      simp [rep,dilation,Sp.Line.scale,Matrix.mul_apply,Fin.sum_univ_two]
  have inf : T.f (σ (i (rep b none * dilation π)) x) = (T.β π).val * T.f x := by
    let u := rep b none * dilation π
    have e : σ (i (u * interchange P)) x = σ (i u) x := by
      rw [map_mul,map_mul,LinearEquiv.mul_apply,hx]
    change T.f (σ (i u) x) = _
    rw [← e,T.upper _ 1 π,map_one,Units.val_one,one_mul] <;>
      simp [u,rep,interchange,dilation,Sp.Line.scale,Matrix.mul_apply,Fin.sum_univ_two]
  rw [map_sum,Fintype.sum_option,inf]
  simp only [aff,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  ring

include int red level direction full irr val split in
theorem hecke_trace [Fintype κ] (onto : Function.Surjective r)
    {x : X} (hx : x ∈ fixedSpace σ U) :
    ∑ g ∈ q.S, σ g x = ((Nat.card κ : k) * (T.α π).val + (T.β π).val) • x := by
  choose b hb using onto
  let c := (Nat.card κ : k) * (T.α π).val + (T.β π).val
  have h : (∑ g ∈ q.S, σ g x) - c • x ∈ fixedSpace σ U :=
    (fixedSpace σ U).sub_mem (fixed_sum q hx) ((fixedSpace σ U).smul_mem c hx)
  apply sub_eq_zero.mp
  apply T.separates irr val split (fun g hg => h _ ((level g).mpr hg))
  intro a ha
  rw [line_sum q r int red i level direction full b hb hx,map_sub,map_sum,map_smul]
  have comm (g) : σ a (σ (i g) x) = σ (i g) (σ a x) := by
    rw [← LinearEquiv.mul_apply,← map_mul,(ha g).eq,map_mul,LinearEquiv.mul_apply]
  simp_rw [comm]
  have hw : σ (i (interchange P)) (σ a x) = σ a x := by
    rw [← comm,hx _ ((level _).mpr (integral_interchange O))]
  rw [map_sub,evaluate_lines i T b π hw,map_smul,smul_eq_mul,sub_self]

include irr in
omit [IsTopologicalGroup A] [TopologicalSpace A] in
theorem scalar_formula (a : Pˣ)
    (central : ∀ g, Commute (i (GeneralLinearGroup.scalar (Fin 2) a)) g) (x : X) :
    σ (i (GeneralLinearGroup.scalar (Fin 2) a)) x =
      ((T.α a).val * (T.β a).val) • x := by
  apply sub_eq_zero.mp
  apply detects T.nz irr
  intro g
  rw [map_sub,map_smul,← LinearEquiv.mul_apply,← map_mul,← (central g).eq,map_mul,
    LinearEquiv.mul_apply,map_sub,T.upper _ a a,map_smul,smul_eq_mul,sub_self] <;>
    simp [GeneralLinearGroup.coe_scalar]

end
end ACSP.ClassSet.Neighbor
