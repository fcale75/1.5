import ACSP.OffDiagonal
import ACSP.CofiniteFactors
import ACSP.SecondSplitting
import ACSP.SpSimple

/-!
# Strong approximation from small rational isometries

At a good prime the intersection of the adelic closure with the local
factor is normal. If central, conjugating any sufficiently small
rational point by the group on one coordinate keeps it in a compact
set. One nonzero off-diagonal coefficient contradicts that bound.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}

namespace LocalAlgebras
variable (J : LocalAlgebras B P) (Q : IsometryFactors B d M) (l : I)

variable (std : Q.standard) (v : HeightOneSpectrum (𝓞 F)) [CharZero D]

def Moving (j : I) : Prop :=
  ∀ W ∈ 𝓝 (1 : M.H), ∃ g, Q.diagonal std g ∈ W ∧ g.val (Pi.basisFun D I j) l ≠ 0

include J in
theorem full_factor (split : LocalGroups.Standard L v (P.norms.n v))
    (normal : CentralOrFull (M.G v)) (j : I) (ne : l ≠ j) (move : Moving Q l std j) :
    (M.factor v).incl.range ≤ adelic (Q.diagonal std) ⊤ := by
  let H := adelic (Q.diagonal std) ⊤
  have cl : IsClosed (H : Set M.H) := Subgroup.isClosed_topologicalClosure _
  have sub (g) : Q.diagonal std g ∈ H :=
    (Subgroup.map _ ⊤).le_topologicalClosure ⟨g,trivial,rfl⟩
  have dense : DenseRange ((M.factor v).proj.comp H.subtype) :=
    (Q.loc_dense v).mono (by rintro _ ⟨g,rfl⟩; exact ⟨⟨_,sub g⟩,rfl⟩)
  rcases normal _ ((M.factor v).normal_of_dense (M.inclusion v) cl dense) with central|full
  · obtain ⟨S,c,gen⟩ := split.generators_normOne
    let f := J.coordinateAction Q l v
    have eq : Subgroup.closure (f '' S) = f.range := by
      rw [← MonoidHom.map_closure,gen,Subgroup.map_top]
    have cp : IsCompact (M.K v : Set (M.G v)) := isCompact_iff_compactSpace.mpr (M.compact v)
    have near := (M.factor v).bounded_subgroup (M.inclusion v) (M.projection v) cl
      (J.compact_axis Q l std v) central (M.K v) cp _ (c.image (J.coordinateAction_continuous Q l v)) eq
    obtain ⟨g,hg,nz⟩ := move _ near
    exact (J.unbounded_entry Q l v split j ne g nz _ cp (hg (sub g))).elim
  rintro _ ⟨x,rfl⟩
  exact show x ∈ H.comap (M.factor v).incl by rw [full]; trivial

end LocalAlgebras

namespace FiniteIsometries
open HamiltonSplit Sp

private theorem axis_cont {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {b e : K}
    (δ : ℍ[K,b,e] ≃ₐ[K] SplitUnitary.Two K) : Continuous δ ∧ Continuous δ.symm :=
  ⟨δ.toLinearEquiv.toContinuousLinearEquiv.continuous,
    δ.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

theorem normal_at (v : Pl) (c : Integral B v) (d : I → Fˣ) :
    CentralOrFull ((groups B d).G v) := by
  let f := algebraMap F (v.adicCompletion F)
  let α : (groups B d).G v ≃* GroupSp I (v.adicCompletion F) :=
    (LocalIsometry.splitChart (B.localModel f) (localDiagonal d f) c.δ c.adj
      (axis_cont c.δ).1 (axis_cont c.δ).2).symm.toMulEquiv
  intro N n
  have : (N.map α.toMonoidHom).Normal := n.map α.toMonoidHom α.surjective
  rcases Sp.normal_subgroup (N.map α.toMonoidHom) with z|all
  · refine Or.inl fun y hy => Subgroup.mem_center_iff.mpr fun g => α.injective ?_
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp (z ⟨y,hy,rfl⟩) _
  exact Or.inr (Subgroup.map_injective α.injective
    (all.trans (by rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr α.surjective])))

variable [CharZero D]
theorem strong_of_moving (norm : B.NormTheorem) {l j : I} (ne : l ≠ j)
    (move : LocalAlgebras.Moving (factors B d) l (standard B d) j) :
    StrongApproximation (diagonal B d) ⊤ (fun _ => ⊤) := by
  let J := FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)
  apply (factors B d).strong_of_factors (standard B d)
  filter_upwards [splittings B,FiniteQuaternions.ordinary B] with w c h
  exact J.full_factor (factors B d) l (standard B d) w h.some (normal_at w c.some d) j ne move

end FiniteIsometries
end
end ACSP.Arithmetic
