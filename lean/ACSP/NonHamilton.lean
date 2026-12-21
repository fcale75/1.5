import ACSP.NormalForms
import ACSP.TransgressionCoordinates
import ACSP.RecognizeHamilton

/-!
# Theorem B for non-Hamilton quaternionic forms, conditional on the inputs

First apply the coordinate restriction to the normalized group, with
the induced level on the plane. Then use the isometry in the signature
argument to return to the lattice in the given Hermitian space.
-/
namespace ACSP.Arithmetic
open Sp Topology Detection Kernel Hermitian Hermitian.QuaternionModel OddDivision Module
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group G] [TopologicalSpace G] {B : QuaternionModel F D}
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G] [CharZero D]
    {n : ℕ} [Fact n.Prime] {v : Place B ℚ_[n]}

section Normalized
variable {J : Type} [Fintype J] [DecidableEq J] {d : Fin 3 ⊕ J → Fˣ}
    [Group.IsPerfect (B.hermitian d).group]

set_option maxHeartbeats 1100000 in
theorem nonHamilton_adelic (ρ : (B.hermitian d).group →* G)
    (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (positive : ∀ i, i ≠ Sum.inl 0 → d i = 1) (hd : B.definite) (norm : B.NormTheorem)
    (a : PlanePlace ρ U v)
    (nonHamilton : ¬ Hamilton F D) (input : PlaneHypotheses (planeDiagonal ρ) (planeLevel ρ U))
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2, ∀ x : (congruence ρ U cp).ker,
      e (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ U cp x)).toAdd :=
  from_coordinates cp dense positive hd norm a κ ck surj met
    (input.vanish (sublevel_compact _ _ _ cp) (plane_dense ρ)
      (positive _ (by simp)) (positive _ (by simp)) hd norm nonHamilton)

end Normalized

variable {V : Type} [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F} {m : ℕ}

set_option maxHeartbeats 1100000 in
theorem nonHamilton_form (normal : CentralOrFull H.group)
    (ρ : H.group →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (sig : Signature H σ e a) (dim : 3 + m = finrank D V) (hd : B.definite) (norm : B.NormTheorem)
    (nonHamilton : ¬ Hamilton F D)
    (data : let ρ' := ρ.comp (sig.coordinates norm dim).toMonoidHom
      Nonempty (PlanePlace ρ' U v) ∧
      PlaneHypotheses (planeDiagonal ρ') (planeLevel ρ' U))
    {M : Type*} (δ : Transgression (p ρ U) M) (size : Nat.card M = 2) :
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : Group.IsPerfect H.group := sig.perfect norm dim normal
  let α := sig.coordinates norm dim
  let ρ' := ρ.comp α.toMonoidHom
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group :=
    Group.IsPerfect.ofSurjective (f := α.symm.toMonoidHom) α.symm.surjective
  obtain ⟨κ,cont,sur,met⟩ := change_sign ρ U cp α δ size
  have eq := nonHamilton_adelic ρ' U cp (change_dense ρ α dense) (positive_entries _ _) hd norm
    data.1.some nonHamilton data.2 κ cont sur met
  let iso := (abEquiv (change_kernel ρ U cp α).some.symm).trans eq.choose
  exact ⟨⟨iso⟩,Finite.of_injective iso iso.injective⟩

end
end ACSP.Arithmetic
