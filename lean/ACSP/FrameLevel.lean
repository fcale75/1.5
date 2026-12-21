import ACSP.FrameFactors
import ACSP.SurfaceKernel
import ACSP.UnitaryCompletion
import ACSP.ReplaceFactor

/-!
# The initial level on the special unitary group

For the bases occurring in the rank argument, split off the product of
the local special linear groups. Replace these factors of any compact
open group by the prescribed matrix level. Its projection to the other
places now has precisely the kernel used in the character argument.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Picard Depth
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {t : ℕ} [Fact t.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : SplitPlaces v G}
    {ρ : (B.hermitian d).group →* G}

/-- The actual projection in the chosen bases, including its sign
and its ordering of the two isotropic summands. -/
def FrameProjection (f : SplitPlaces v G) (z : B.PlaneFrame d)
    (w : Factor (Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t])) (adelic ρ (specialGroup z))) : Prop :=
  ∃ a : (F →ₐ[ℚ] ℚ_[t]) → GroupSp (Fin 3) ℚ_[t],
    (∀ i, (v i).Conjugates z (a i)) ∧
    ∀ y i, specialLevi (Fin 3) ℚ_[t] (w.proj y i) =
      (a i)⁻¹ * (f.split i).proj y.val * a i

theorem split_at_frame
    (pr : ∀ i, Continuous (f.split i).proj)
    (rat : ∀ i g, (f.split i).proj (ρ g) = (v i).rational d g)
    (z : B.PlaneFrame d) (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* adelic ρ (specialGroup z))
    (basis : f.BasisAt z (adelic ρ (specialGroup z)).subtype σ) :
    ∃ w : Factor (Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t])) (adelic ρ (specialGroup z)),
      w.incl = σ ∧ Continuous w.incl ∧ Continuous w.proj ∧ FrameProjection f z w := by
  obtain ⟨a,test,value⟩ := basis
  obtain ⟨w,eq,inc,proj,read⟩ := f.family.subgroup_product (specialLevi (Fin 3) ℚ_[t])
    (adelic ρ (specialGroup z)).subtype σ IsEmbedding.subtypeVal embedding_specialLevi
    f.cont pr a (fun i => (v i).subgroup z) test (by
    intro y i
    have emb : IsEmbedding (f.split i).incl :=
      (show Function.LeftInverse (f.split i).proj (f.split i).incl from (f.split i).left).isEmbedding
        (pr i) (f.cont i)
    refine (f.split i).project_closure ρ (specialGroup z) emb (f.part i)
      ((v i).subgroup_closed z) ?_ y
    intro x hx
    rw [rat]
    exact (v i).in_subgroup z hx) value
  exact ⟨w,eq,inc,proj,a,test,read⟩

end
end ACSP.Arithmetic

namespace ACSP.Picard.Sim
open Topology Matrix Detection Depth Shear
noncomputable section
variable {I A : Type} [Finite I] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {t : ℕ} [Fact t.Prime] (w : Factor (Split ℚ_[t] I) A)
    (inc : Continuous w.incl) (pr : Continuous w.proj)
    (V : OpenSubgroup A) (q : ℕ) (Y : I → Mat ℚ_[t])

abbrev initial (inc : Continuous w.incl) (pr : Continuous w.proj) :=
  w.replaceFactor (localLevel q Y) V inc pr

theorem initial_compact {k : Type} [Field k] [IsAlgClosed k] (tk : (t:k) ≠ 0)
    (cp : IsCompact (V : Set A)) : IsCompact (initial w V q Y inc pr : Set A) :=
  w.compact_replace inc pr _ _ (localLevel_compact Y tk) cp

def awayMap (inc : Continuous w.incl) (pr : Continuous w.proj) :
    (initial w V q Y inc pr).toSubgroup →* V.toSubgroup :=
  (w.outside.comp (initial w V q Y inc pr).toSubgroup.subtype).codRestrict V.toSubgroup
    (fun x => x.property.2)

theorem away_continuous : Continuous (awayMap w V q Y inc pr) :=
  ((continuous_id.mul (inc.comp pr).inv).comp continuous_subtype_val).subtype_mk _

theorem away_kernel :
    (awayMap w V q Y inc pr).ker.map (initial w V q Y inc pr).toSubgroup.subtype =
      awayLevel (w.incl.comp (splitMap (PadicInt.subring t) t (2*q) Y)) := by
  ext x
  rw [away_iff]
  have local_iff (y : Split ℚ_[t] I) :
      y ∈ localLevel q Y ↔ matrixLevel q Y y :=
    (away_iff (q := q) Y (MonoidHom.id _) y).trans
      (show (∃ z, matrixLevel q Y z ∧ z = y) ↔ _ by simp)
  constructor
  · rintro ⟨a,ha,rfl⟩
    have one : a.val * (w.incl (w.proj a.val))⁻¹ = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    exact ⟨w.proj a.val,(local_iff _).mp a.property.1,(mul_inv_eq_one.mp one).symm⟩
  rintro ⟨y,hy,rfl⟩
  have mem : w.incl y ∈ initial w V q Y inc pr :=
    (w.incl_replace inc pr _ _ _).mpr ((local_iff _).mpr hy)
  exact ⟨⟨_,mem⟩,MonoidHom.mem_ker.mpr (Subtype.ext (w.outside_incl y)),rfl⟩

end
end ACSP.Picard.Sim

