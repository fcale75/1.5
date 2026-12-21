import ACSP.ModTwoConductor

/-! # A local parameter need only match the residual polynomials on wild inertia -/
namespace ACSP.Hecke.Wild
open Matrix OddDivision IsUltrametricDist Filter Topology
noncomputable section
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
variable {k : Type} [Field k] [CharP k 2] {π : order (PadicAlgCl 2) →+* k}

theorem Reduces.congr {x y : K} {a : k} (h : Reduces π x a) (lt : ‖y-x‖ < 1) :
    Reduces π y a := by
  obtain ⟨u,rfl,rfl⟩ := h
  let z : O := ⟨y-u.val,lt.le⟩
  have small : ‖z.val‖ < 1 := lt
  have nz : ‖(2:K)‖ > 0 := norm_pos_iff.mpr two_ne_zero
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).eventually
    (gt_mem_nhds nz)).exists
  have dv : (2:O) ∣ z^n := by
    apply (divisible two_ne_zero).mpr
    rw [Subring.coe_pow,norm_pow,← one_add_one_eq_two (R := O),Subring.coe_add,Subring.coe_one,
      one_add_one_eq_two]
    exact hn.le
  obtain ⟨w,hw⟩ := dv
  have zero : π z = 0 := by
    by_contra ne
    apply pow_ne_zero n ne
    rw [← _root_.map_pow,hw,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]
  refine ⟨z+u,?_,by rw [map_add,zero,zero_add]⟩
  exact sub_add_cancel y u.val

end
end ACSP.Hecke.Wild

namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Filter Matrix QuadraticForms LocalInertia
open Hecke Hecke.Wild OddDivision FiniteIdeles Hermitian Arithmetic.FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {a : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F
variable {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

/-- Preserve the actual Swan sum, even if the two characteristic-zero
representations on wild inertia are presented independently. -/
theorem swan_of_local_parameter
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    {φ : wild (v.adicCompletion F) →* GL (Fin 2) (PadicAlgCl 2)}
    {s : ℕ} (sw : WildSwan φ s)
    (eq : ∀ g, ResiduallyEqual (φ g) (ρ ((R).decomposition v g.val))) :
    Swan (ρ.comp ((R).decomposition v)) s := by
  obtain ⟨π,_⟩ := padic_reduction 2
  let M := integralModel ρ ct
  apply (model_swan_iff π M ct odd).mpr
  apply Swan.of_wild
  let δ := ((R).decomposition v).comp (wild L).subtype
  have act (g : wild L) : ReducesPolynomial π (φ g) ((M.modRep π).comp δ g) := by
    have h := M.reduces π (δ g)
    exact ⟨h.1.congr (eq g).1,h.2.congr (eq g).2⟩
  have hp := below_prime v
  have ho := odd_below odd
  have un := FrobeniusPlaces.norm_natural hp (below_mem v)
  refine WildSwan.reduce hp ho un act ?_ sw
  intro g
  have near := ((M.modRep_lc π).comp_continuous ((R).decomposition_continuous v)).eventually_eq 1
  simp only [Function.comp_apply,map_one] at near
  obtain ⟨j,hj⟩ := wild_power g.property hp un _ near
  refine ⟨below v ^ j,ho.pow,?_⟩
  rw [← _root_.map_pow]
  exact hj

theorem residual_iff_modTwo
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) : ResidualConductor v ρ a ↔ ModTwoConductor v ρ a := by
  refine ⟨?_,fun h => h.residual ct odd⟩
  rintro ⟨φ,s,h,b,eq⟩
  exact (modTwoConductor_iff ct odd).mpr ⟨s,swan_of_local_parameter ct odd h eq,b⟩

end
end ACSP.LocalGroups
