import ACSP.InitialTheta

/-!
# Theorem A on the restricted product of the quaternionic isometry groups

Only one initial level at two and one system of coherent translation
operators are used. The conclusion is about the tower defined by
projection of the lattice to each odd factor.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


namespace Choices
variable (S : Choices B d) (i : I) (v : OddPlace F)

theorem commute : ∀ h ∈ (S.place v).factor.incl.range,
    ∀ u ∈ outside (S.level i) ((S.product i).w v), Commute h u := by
  rintro _ ⟨x,rfl⟩ u hu
  exact (S.place v).factor.apart x u ((S.product i).fixed_outside v hu)

def occurrence (k : Type) [Field k] [CharP k 2] [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ) : Prop :=
  Occurs (ι := (S.place v).factor.incl) (S.tower i v).levels (S.compact_level i) dense
    ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v) (S.commute i v) k

end Choices

variable [CharP k 2] [IsAlgClosed k] {V : Inversion.Cover k} {Q : V.Square}
    {Y : Type} [AddCommGroup Y] [Module k Y] {base : V.H → Y → Z}

namespace Operators
variable (H : Operators A S i)

def translations (J : Initial H)
    (cen : ∀ v : OddPlace F, Centrality (p ρ (S.level i)).ker (p ρ (S.level i))
      ((L).factor v.val).incl.range)
    (mem : ∀ z y, base z y ∈ H.initial)
    (ref : ∀ z, Q.seq.Value V.onIdeal z 1 → ∀ y, A.classes H.pointAt (base z y) = base z y)
    (v : OddPlace F) :
    OddProduct.TranslationData A ρ (S.product i) Q base H.pointAt v where
  loc := S.tower i v
  ι := (S.place v).factor.incl
  level := S.theta i v
  normal := (S.place v).factor.normal
  central := by rw [(S.place v).range]; exact cen v
  integral := S.integral i v
  ψ := H.ψ v
  conductor := H.conductor v
  half := half v.val v.property
  u := H.u v
  law := H.law v
  lifts := H.lifts J.trivial v
  mem z y w _ := mem z y w
  fixed z y := mem z y v
  reflect := ref
  l := v.p
  decay := v.decay
  nz := v.nonzero k

end Operators

variable {M T M' T' : Type} [AddCommGroup M] [Module k M] [AddCommGroup T] [Module k T]
    [AddCommGroup M'] [Module k M'] [AddCommGroup T'] [Module k T']
    {E₀ : Evaluation k M T} {E' : Evaluation k M' T'}
    {r₀ : M →ₗ[k] M} {t : M' →ₗ[k] M'}

set_option maxHeartbeats 1800000 in
theorem hamilton_isometries [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ)
    (cen : ∀ v : OddPlace F, Centrality (p ρ (S.level i)).ker (p ρ (S.level i))
      ((L).factor v.val).incl.range)
    (H : Operators A S i) (J : H.Initial)
    (mem : ∀ z y, base z y ∈ H.initial)
    (ref : ∀ z, Q.seq.Value V.onIdeal z 1 → ∀ y, A.classes H.pointAt (base z y) = base z y)
    (f : Pull E₀ E r₀ (A.middle H.pointAt).toLinearMap)
    (tr : ∀ z, Q.seq.Value V.onIdeal z 1 → Translates E₀ r₀ E' t Y Q z)
    (v : OddPlace F) (a : FieldAt v)
    (plus : ∀ z e y, H.u v (ReflectionRoot.shift i a) (base z y) =
      f.classes ((tr z e).plus y))
    (minus : ∀ z e y, H.u v (-(ReflectionRoot.shift i a)) (base z y) =
      f.classes ((tr z e).minus y)) :
    (∃ z y, Q.seq.Value V.onIdeal z 1 ∧ Detected A ρ (S.level i) (S.product i).two (base z y)) ∧
      (∀ w, S.occurrence i w k dense) ∧
      Infinite (Ab (congruence ρ (S.level i) (S.compact_level i)).ker) ∧
      Infinite (congruence ρ (S.level i) (S.compact_level i)).ker := by
  obtain ⟨det,occ,inf⟩ := OddProduct.from_lifts (S.compact_level i) dense H.pointAt
    (H.translations J cen mem ref) (S.reflect i) f tr v a plus minus
  exact ⟨det,fun w => occ w,inf⟩

end HamiltonSplit
end
end ACSP.Arithmetic
