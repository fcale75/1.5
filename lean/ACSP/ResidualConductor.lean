import ACSP.ResidualWildTransfer
import ACSP.DivisionParameterTrace
import ACSP.ParityComparison

/-! # A local Swan bound using just the residual polynomial on wild inertia -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] [Field k] {φ : wild K →* GL (Fin 2) k} {s p : ℕ}

theorem WildSwan.odd_order (h : WildSwan φ s) (prime : p.Prime) (odd : Odd p)
    (unit : ∀ n : ℕ, ¬ p ∣ n → ‖(n:K)‖ = 1) (g : wild K) :
    ∃ m : ℕ, Odd m ∧ φ g ^ m = 1 := by
  obtain ⟨E,_,_,fd,_,_,_,_,_,fac,_,_⟩ := h
  have op := (InfiniteGalois.isOpen_iff_finite E).mpr fd
  obtain ⟨a,ha⟩ := wild_power g.property prime unit _
    (op.mem_nhds E.fixingSubgroup.one_mem)
  refine ⟨p^a,odd.pow,?_⟩
  rw [← _root_.map_pow]
  exact fac _ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ha)

end
end ACSP.LocalInertia

namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix FiniteIdeles Hecke QuadraticForms
open Arithmetic.FiniteIsometries Hermitian LocalInertia
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {a : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable {ρ σ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

/-- The exponent a belongs to the local automorphic factor. A
characteristic-zero parameter bounding a can differ from the global
representation even on wild inertia. -/
def ResidualConductor (v : HeightOneSpectrum (𝓞 F))
    (ρ : Galois F →* GL (Fin 2) K) (a : ℕ) : Prop :=
  ∃ (φ : wild (v.adicCompletion F) →* GL (Fin 2) K) (s : ℕ),
    WildSwan φ s ∧ a ≤ 2+s ∧
    ∀ g, ResiduallyEqual (φ g) (ρ ((R).decomposition v g.val))

theorem ResidualConductor.of_congruent
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (σ g).val i j))
    (h : ResidualFrobenius σ ρ) (art : ArtinAt v σ a) :
    ResidualConductor v ρ a := by
  obtain ⟨s,sw,eq⟩ := art
  exact ⟨_,s,sw.restrict_wild,by omega,fun _ => h.all cs ct _⟩

theorem ArtinAt.residual (h : ArtinAt v ρ a) : ResidualConductor v ρ a := by
  obtain ⟨s,sw,eq⟩ := h
  refine ⟨_,s,sw.restrict_wild,by omega,fun g => ?_⟩
  simp [ResiduallyEqual]

theorem ResidualConductor.tame (h : ResidualConductor v ρ a)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) (tame : (R).wild v ≤ ρ.ker) : a ≤ 2 := by
  obtain ⟨φ,s,sw,le,matchAt⟩ := h
  by_contra! gt
  obtain ⟨g,ne⟩ := sw.trace_ne _ (by omega)
  have hp := below_prime v
  have ho := hp.odd_of_ne_two (by
    intro eq
    have hm := below_mem v
    rw [eq,Nat.cast_ofNat] at hm
    exact odd hm)
  obtain ⟨m,hm,pow⟩ := sw.odd_order hp ho (FrobeniusPlaces.norm_natural hp (below_mem v)) g
  have id : ρ ((R).decomposition v g.val) = 1 :=
    MonoidHom.mem_ker.mp (tame ⟨g.val,g.property,rfl⟩)
  have eq := matchAt g
  unfold ResiduallyEqual at eq
  rw [id,Units.val_one,trace_one,Fintype.card_fin,Nat.cast_ofNat,det_one] at eq
  apply ne
  rw [Wild.odd_residual_identity _ hm pow eq.1 eq.2,Units.val_one,
    trace_one,Fintype.card_fin,Nat.cast_ofNat]

end
end ACSP.LocalGroups
