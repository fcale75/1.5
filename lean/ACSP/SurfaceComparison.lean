import ACSP.UniformSurface
import ACSP.BlockSurface
import ACSP.ProjectFrame
import ACSP.InducedLevel
import ACSP.SplitFamily

/-!
# Applying the geometric comparison in both cases of Theorem B

For each rational frame, the comparison only has to be supplied for
one compact level away from t and its refinements. The local product,
the arithmetic completion, and the transfer to eigencharacters come
from the previous constructions.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Picard Depth
noncomputable section

variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : (B.hermitian d).group →* G}
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : SplitPlaces v G}

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

def SurfaceComparison (ρ : (B.hermitian d).group →* G) (f : SplitPlaces v G)
    (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (z : B.PlaneFrame d),
    Sim.Away.Inclusion z t (Arithmetic.diagonal (f.family.bundle.outside.comp ρ) (specialGroup z)) ∧
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → QuadraticAlgebra F B.a 0 →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F (QuadraticAlgebra F B.a 0) x) = i x) →
      Sim.Away.Comparison z (Coeff ℓ) τ

variable [IsTotallyReal F]

set_option maxHeartbeats 1000000 in
omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem SurfaceComparison.apply (s : SurfaceComparison ρ f ℓ)
    (pr : ∀ i, Continuous (f.split i).proj)
    (rat : ∀ i g, (f.split i).proj (ρ g) = (v i).rational d g)
    (st : SplitAt F t) (hv : ∀ i, (v i).σ = i.toRingHom) (ne : ℓ ≠ t) (hd : B.definite)
    (z : B.PlaneFrame d) (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* adelic ρ (specialGroup z))
    (basis : f.BasisAt z (adelic ρ (specialGroup z)).subtype σ)
    (q : ℕ) (Y : (F →ₐ[ℚ] ℚ_[t]) → Shear.Mat ℚ_[t]) (_unit : ∀ i, IsUnit (Y i)) :
    Sim.Cohomology (t := t) (q := q) (I := F →ₐ[ℚ] ℚ_[t])
      (Coeff ℓ) (Arithmetic.diagonal ρ (specialGroup z))
      (σ.comp (splitMap (PadicInt.subring t) t (2*q) Y)) := by
  obtain ⟨w,eq,inc,proj,read⟩ := split_at_frame pr rat z σ basis
  subst σ
  obtain ⟨i⟩ : Nonempty (F →ₐ[ℚ] ℚ_[t]) :=
    Fintype.card_pos_iff.mp (by rw [st.count]; exact Module.finrank_pos)
  obtain ⟨j,hj,comm⟩ := read.outside z basis inc proj
  obtain ⟨τ,C,ex,at_t⟩ := read.matrices z rat i
  have ext (l : F →ₐ[ℚ] ℚ_[t]) (x : F) :
      τ l (algebraMap F (QuadraticAlgebra F B.a 0) x) = l x := by rw [ex,hv]; rfl
  obtain ⟨D₀⟩ := ((s z).2 τ ext).frame z (s z).1
  obtain ⟨D₁⟩ := D₀.in_bases z (EmbeddingPrime.quadratic st τ ext) i C at_t j hj comm
  obtain ⟨S⟩ := D₁.assemble z inc proj
  obtain ⟨X⟩ := S.uniform z i q Y
  exact X.cohomology z i (CharP.cast_ne_zero_of_ne_of_prime (Coeff ℓ) (Fact.out : t.Prime) ne) hd

variable {L M : LocalGroups (HeightOneSpectrum (𝓞 F))} {Y : AmbientPlane B d M}

theorem PlaneCoordinates.comparison_of_surfaces
    {K A : Type} [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {r : Ramified B K A} {P : LocalGroups.LocalNorms (F := F) L}
    {C : PlaneCoordinates r Y P} (H : C.Family v)
    (ne : ℓ ≠ t) (hd : B.definite)
    (s : SurfaceComparison Y.diagonal H.factors.atSplit ℓ) :
    PlaneCoordinates.Comparison H ℓ :=
  s.apply (fun i => (H.c i).ambient.place.pr) H.rational H.split H.field ne hd

namespace AmbientPlane.LocalActions
theorem comparison_of_surfaces (Q : Y.LocalActions) (A : AuxiliaryPrimes B ℓ) (hd : B.definite)
    (s : SurfaceComparison Y.diagonal (Q.splitFactors A) ℓ) :
    Q.comparison A :=
  s.apply (fun i => (Q.chart (A.v i)).place.pr) (fun i => (Q.chart (A.v i)).rational)
    A.st A.field A.ne hd
end AmbientPlane.LocalActions

end
end ACSP.Arithmetic
