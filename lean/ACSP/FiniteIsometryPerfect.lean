import ACSP.RamifiedNormal
import ACSP.ReductionSplit
import ACSP.CentralAwayFixed
import ACSP.ShearFixed

/-!
# Perfectness at every finite place

The reduced norm theorem gives a hyperbolic pair even at a division
place above 2. At a split place the group is symplectic. In particular
we can apply the local fixed vector argument to the plane independently
of any theorem on the abelianization of its rational points.
-/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Topology NumberField IsDedekindDomain OddDivision Sp
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
noncomputable section
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Nontrivial I] (B : QuaternionModel F D)
    (d : I → Fˣ) (norm : B.NormTheorem)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

include norm in
theorem perfect_at (v : Pl) : Group.IsPerfect ((groups B d).G v) := by
  let K := v.adicCompletion F
  let σ := algebraMap F (v.adicCompletion F)
  let a := localDiagonal d σ
  let e := (factors B d).model v
  suffices Group.IsPerfect ((B.localModel σ).hermitian a).group from
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  by_cases dv : B.divisionAt v
  · let R : CompletedDivision B (v.adicCompletion F) := ⟨σ,dv⟩
    have iso : ∃ z, (R.model.hermitian a).h z z = 0 ∧ z ≠ 0 := by
      obtain ⟨i,j,ne⟩ := exists_pair_ne I
      obtain ⟨x,y,h,_⟩ := hyperbolic d v norm ne
      refine ⟨x,h.1,?_⟩
      intro eq
      have one := h.2.2.1
      change x = 0 at eq
      simp [eq,QuaternionModel.hermitian] at one
    exact (R.model.isometry_normal a (Isotropic.normal R.model a iso)).1
  obtain ⟨δ,adj⟩ := SplitReduction.splitting dv
  let f := ((B.localModel σ).standardRows a δ adj).equiv
  have : Group.IsPerfect (GroupSp I (v.adicCompletion F)) := Sp.perfect
  exact Group.IsPerfect.ofSurjective (f := f.toMonoidHom) f.surjective

include norm in
theorem dense_commutator : Dense (commutator (groups B d).H : Set (groups B d).H) :=
  dense_commutator_of_local (L := groups B d) (perfect_at B d norm)

end
end ACSP.Arithmetic.FiniteIsometries
