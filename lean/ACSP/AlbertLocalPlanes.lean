import ACSP.AlbertReflection
import ACSP.AlbertLocalFive
import ACSP.AlbertLocalLengths
import ACSP.IsometryLocalNormal

/-! # A normal subgroup containing the first reflection contains every quaternionic plane -/
namespace ACSP.Cayley.Double
open Hermitian Arithmetic NumberField IsDedekindDomain Sp
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F

theorem local_plane_normal {D : Type} [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) (ha : B.a ≠ 0) (hb : B.b ≠ 0) (d : Kˣ) :
    CentralOrFull (isometries (gram (D := D) (d:K))) := by
  apply FiniteIsometries.normal_transfer (rowEquiv B d)
  rcases BinarySplit.norm_or_division B ha with ⟨u,t,h⟩|div
  · let δ := B.equiv.trans (BinarySplit.equiv u t h ha hb)
    have adj (x : D) : δ (star x) = Matrix.adjugate (δ x) := by
      change BinarySplit.matrix u t (B.equiv (star x)) = _
      rw [B.conj]
      exact BinarySplit.adjoint u t _
    apply FiniteIsometries.normal_transfer ((B.standardRows (weights d) δ adj).equiv.symm)
    exact fun N n => Sp.normal_subgroup N
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  let : IsDomain D := NoZeroDivisors.to_isDomain _
  let : FiniteDimensional K D := B.vector.finiteDimensional
  let : DivisionRing D := divisionRingOfFiniteDimensional K D
  have : CharZero D := (RingHom.charZero_iff (algebraMap K D).injective).mp inferInstance
  obtain ⟨q,hq⟩ := LocalQuaternion.division_norm v B (-d.val) (neg_ne_zero.mpr d.ne_zero)
  apply Isotropic.normal B
  refine ⟨![q,0,1],?_,?_⟩
  · simp [QuaternionModel.hermitian,Fin.sum_univ_three,weights,← B.nrd_scalar,hq]
  intro h
  exact one_ne_zero (show (1:D) = 0 from congrFun h 2)

variable {O : Type} [NonAssocRing O] [Module (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O] {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
local notation "G" => automorphisms (weights d) S

theorem local_plane_le {D : Type} [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) (C : Coordinates K D O)
    (ha : B.a ≠ 0) (hb : B.b ≠ 0) (N : Subgroup G) [N.Normal]
    (ax : reflection d S ∈ N) : (C.subgroup B d S).range ≤ N := by
  let f := C.subgroup B d S
  have mem : axis d ∈ N.comap f := by
    change C.subgroup B d S (axis d) ∈ N
    rw [C.unique_axis B (reflection_axis d S)]
    exact ax
  rcases local_plane_normal v B ha hb d (N.comap f) inferInstance with le|eq
  · exact (exchange_ne B d (Subgroup.mem_center_iff.mp (le mem) (exchange d))).elim
  rintro _ ⟨x,rfl⟩
  exact show x ∈ N.comap f by rw [eq]; trivial

end
end ACSP.Cayley.Double
