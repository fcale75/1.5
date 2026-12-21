import ACSP.SmallQuaternion
import ACSP.AdelicCompact

/-!
# Compact sets of norm-one adeles

For a fixed rational quaternion t, bound both a unit and its inverse
by the lattice multiplied on the right by t⁻¹ and its conjugate.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open IntegralCoefficients
namespace LocalAlgebras
variable (J : LocalAlgebras B P) (t : Dˣ)

def region (v : Pl) : Set (B.completed v) :=
  (fun a => a * (J.model v (J.rational v t)).inv) '' IntegralCoefficients.lattice B v

def box (v : Pl) : Set (L.G v) :=
  {g | (J.model v g).val ∈ J.region t v ∧ (J.model v g).inv ∈ star '' J.region t v}

theorem box_compact (v : Pl) : IsCompact (J.box t v) := by
  have h : IsCompact (J.region t v) :=
    (IntegralCoefficients.compact B v).image (continuous_id.mul continuous_const)
  have c := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (h.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr (h.image continuous_star)))
  exact (J.model v).toHomeomorph.isCompact_preimage.mpr c

theorem box_integral : ∀ᶠ v : Pl in cofinite, J.box t v ⊆ L.K v := by
  filter_upwards [J.order,J.rational_integral t,ring_almost_everywhere B] with v ord ht mul
  have sub : J.region t v ⊆ IntegralCoefficients.lattice B v := by
    rintro _ ⟨a,ha,rfl⟩
    exact mul _ ha _ ((ord _).mp ht).2
  intro g hg
  apply (ord g).mpr
  refine ⟨sub hg.1,?_⟩
  obtain ⟨z,hz,eq⟩ := hg.2
  obtain ⟨r,i,j,k⟩ := sub hz
  rw [← eq]
  simp only [integralCoefficients,QuaternionAlgebra.re_star,QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star,QuaternionAlgebra.imK_star,zero_mul,add_zero]
  exact ⟨r,neg_mem i,neg_mem j,neg_mem k⟩

def regionOne : Set P.norms.ν.ker := {x | ∀ v, x.val v ∈ J.box t v}

theorem compact_regionOne : IsCompact (J.regionOne t) := by
  let _ := FiniteIdeles.separated F
  have closed : IsClosed (P.norms.ν.ker : Set L.H) :=
    isClosed_eq P.norms.continuous continuous_const
  exact (IsClosedEmbedding.subtypeVal (p := fun x => x ∈ P.norms.ν.ker) closed).isCompact_preimage
    (L.compact_box (J.box t) (J.box_compact t) (J.box_integral t))

theorem mem_regionOne (x : P.norms.ν.ker)
    (h : ∀ v : Pl, integralCoefficients B v (J.model v (x.val v * J.rational v t)).val) :
    x ∈ J.regionOne t := by
  intro v
  have hr : (J.model v (x.val v)).val ∈ J.region t v := by
    refine ⟨_,h v,?_⟩
    simp only [map_mul,Units.val_mul,mul_assoc,Units.val_inv,mul_one]
  refine ⟨hr,_,hr,?_⟩
  have one := J.norm_one_at x v
  exact left_inv_eq_right_inv (J.model v (x.val v)).inv_val one |>.symm

end LocalAlgebras
end
end ACSP.Arithmetic
