import ACSP.OddDimension
import ACSP.IsometryCoordinates
import ACSP.RationalCoordinates

/-!
# The odd ramification criterion for a Hermitian space

The conclusion is about the original rational group and the original
lattice. The local arithmetic hypotheses are stated in the coordinates
obtained from the signature and the reduced norm theorem.
-/
namespace ACSP
open Hermitian Hermitian.QuaternionModel Kernel Module OddDivision
noncomputable section

namespace Hermitian.QuaternionModel.Signature
variable {F D V : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {B : QuaternionModel F D} {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F}
    (sig : Signature H σ e a) (norm : B.NormTheorem) {m : ℕ} (dim : 3 + m = finrank D V)

abbrev diagonal (sig : Signature H σ e a) (m : ℕ) := oneNegative (Units.mk0 a sig.nonzero) m

def coordinates (sig : Signature H σ e a) (norm : B.NormTheorem) (dim : 3 + m = finrank D V) :
    (B.hermitian (sig.diagonal m)).group ≃* H.group :=
  (sig.group_coordinates B norm dim).choose_spec.choose

theorem coordinates_spec :
    ∃ f : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] V, f (Pi.basisFun D _ (.inl 0)) = e ∧
      (∀ x y, H.h (f x) (f y) = (B.hermitian (sig.diagonal m)).h x y) ∧
      ∀ g x, (sig.coordinates norm dim g).val (f x) = f (g.val x) :=
  ⟨_,(sig.group_coordinates B norm dim).choose_spec.choose_spec⟩

end Hermitian.QuaternionModel.Signature

namespace Arithmetic
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {F D V K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {r : Ramified B K A} {H : Form D V}
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    [CharZero D] [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    {σ : F →+* ℝ} {e : V} {a : F} {m : ℕ} {n : ℕ} [Fact n.Prime] {v : Place B ℚ_[n]}

set_option maxHeartbeats 1100000 in
theorem odd_form [Group.IsPerfect H.group]
    (ρ : H.group →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (sig : Signature H σ e a) (dim : 3 + m = finrank D V) (hd : B.definite) (norm : B.NormTheorem)
    [Group.IsPerfect (r.group (sig.diagonal m ∘ Sum.inl))]
    [IsSimpleGroup (r.group (sig.diagonal m ∘ Sum.inl) ⧸
      Subgroup.center (r.group (sig.diagonal m ∘ Sum.inl)))]
    (data : let ρ' := ρ.comp (sig.coordinates norm dim).toMonoidHom
      Nonempty (PlanePlace ρ' U v) ∧
      AdelicHypotheses r (planeDiagonal ρ') (planeLevel ρ' U) T ∧
      ∃ κ : (p ρ' U).ker →* Multiplicative (ZMod 2), Continuous κ ∧
        Function.Surjective κ ∧ Metaplectic (GroupOf ρ' U) κ) :
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let α := sig.coordinates norm dim
  let ρ' := ρ.comp α.toMonoidHom
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group :=
    Group.IsPerfect.ofSurjective (f := α.symm.toMonoidHom) α.symm.surjective
  let κ := data.2.2.choose
  have h := data.2.2.choose_spec
  have eq := odd_adelic ρ' U cp (change_dense ρ α dense) (positive_entries _ _) hd norm
    data.1.some data.2.1 κ h.1 h.2.1 h.2.2
  let iso := (abEquiv (change_kernel ρ U cp α).some.symm).trans eq.choose
  exact ⟨⟨iso⟩,Finite.of_injective iso iso.injective⟩

end Arithmetic
end
end ACSP
