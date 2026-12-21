import ACSP.SplitLine

/-! # The plane factors of the finite adelic group above a completely split prime -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    {C : PlaneCoordinates r Y P}

structure Family (C : PlaneCoordinates r Y P)
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) where
  split : SplitAt F t
  gt : r.p < t
  field : ∀ i, (v i).σ = i.toRingHom
  c : ∀ i, C.SplitLine (v i)

namespace Family
variable {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} (H : C.Family v)

theorem distinct (i j : F →ₐ[ℚ] ℚ_[t]) (ne : i ≠ j) :
    (H.c i).ambient.place.v ≠ (H.c j).ambient.place.v := by
  change EmbeddingPrime.place (v i).σ ≠ EmbeddingPrime.place (v j).σ
  rw [H.field,H.field]
  exact fun e => ne (EmbeddingPrime.injective H.split e)

include H in
theorem away (i : F →ₐ[ℚ] ℚ_[t]) : EmbeddingPrime.place (v i).σ ≠ C.w := by
  let _ : Fact r.p.Prime := ⟨r.prime⟩
  exact EmbeddingPrime.away _ C.over (ne_of_gt H.gt)

def factors : PlaneFactors r d v M.H P.norms.ν.ker where
  split i := (H.c i).ambient.place.factor
  div := C.division
  disjoint i j ne := (H.c i).ambient.place.disjoint (H.c j).ambient.place (H.distinct i j ne)
  sd i x := by
    change (H.c i).ambient.e.symm
      ((M.factor (EmbeddingPrime.place (v i).σ)).proj ((M.factor C.w).incl (C.group x))) = 1
    rw [M.disjoint (H.away i),map_one]
  ds i x := by
    change C.group.symm ((M.factor C.w).proj
      ((M.factor (EmbeddingPrime.place (v i).σ)).incl ((H.c i).ambient.e x))) = 1
    rw [M.disjoint (H.away i).symm,map_one]
  cont i := (H.c i).ambient.place.inc
  part i := (H.c i).ambient.place.part
  partR := by rw [C.part]; exact (M.inclusion C.w).comp (M.projection C.w)
  τ := C.axis.action
  inj := C.axis.injective
  ct := C.axis.continuous
  isplit i := (H.c i).isplit
  idiv := C.idiv
  cr := C.continuous_idiv
  eqR := C.axis_div
  eqS i := (H.c i).axis_split

theorem rational (i : F →ₐ[ℚ] ℚ_[t]) (g : (B.hermitian d).group) :
    (H.factors.split i).proj (Y.diagonal g) = (v i).rational d g :=
  (H.c i).ambient.rational g

theorem atSL (i : F →ₐ[ℚ] ℚ_[t]) (g : SpecialLinearGroup (Fin 2) ℚ_[t]) :
    (H.c i).split.factor.incl (SpecialLinearGroup.toGL g) = (H.factors.i i g).val :=
  (H.c i).atSL g

theorem line (δ : P.norms.ν.ker) (mem : δ ∈ C.points.normOne.range) :
    ∃ u : unitary D, Y.diagonal (B.axis d 2 u) = H.factors.τ δ := by
  obtain ⟨u,rfl⟩ := mem
  exact ⟨u,C.rational u⟩

end Family
end PlaneCoordinates
end
end ACSP.Arithmetic
