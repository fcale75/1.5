import ACSP.BlockType

/-!
# Nonvanishing from the original regular character

The only representation-theoretic datum at the start is an
eigenvector on the matrix factors at depth 2q+1. No character at
depth q+1 and no Jacquet module are assumed.
-/
namespace ACSP.Picard
open Matrix Frequency
open scoped Matrix

variable {G : Type} {B F I J k V : Type*} [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [Fintype J] [DecidableEq J]
    {P U : Subgroup G} {O : Subring F} {t q : ℕ} [Fact t.Prime]
    {π : O} {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    [TopologicalSpace F] (H : Conductor π r ψ ψ₀)
    (D : Blocks P (π^(q+1)) I J B)
    {ρ : G →* V ≃ₗ[k] V} {v : V} {d : I → J → ZMod t}

namespace Conductor

include H in
theorem nonzero_level (q : ℕ) : (π^(q+1)).val ≠ 0 := by
  rw [Subring.coe_pow]
  exact pow_ne_zero _ H.nz

include H in
theorem deep (q : ℕ) : (π^(q+1)).val⁻¹ ∉ O := by
  intro mem
  let u : O := ⟨_,mem⟩
  have eq : π^(q+1) * u = 1 := Subtype.ext (mul_inv_cancel₀ (H.nonzero_level q))
  have e := congrArg r eq
  rw [map_mul,map_pow,H.red,zero_pow (Nat.succ_ne_zero _),zero_mul,map_one] at e
  exact zero_ne_one e

include H in
theorem principal_unit (q : ℕ) (X : Matrix J J O) : IsUnit (1 + π^(q+1) • X) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply H.units
  have z : r (π^(q+1)) = 0 := by rw [map_pow,H.red,zero_pow (Nat.succ_ne_zero _)]
  rw [RingHom.map_det,reduces_to_one r z,det_one]
  exact one_ne_zero

end Conductor

namespace Blocks

def Highest (ψ₀ : ZMod t → kˣ) (r : O →+* ZMod t) (ρ : G →* V ≃ₗ[k] V)
    (v : V) (d : I → J → ZMod t) : Prop :=
  ∀ i X, ρ (D.block i (π^q • X)).val v = (ψ₀ (trace (diagonal (d i) * r.mapMatrix X)) : k) • v

include H in
theorem deepest (top : D.Highest ψ₀ r ρ v d) (i : I) (X : Matrix J J O) :
    (ρ.comp P.subtype) (D.block i (π^(q+1) • X)) v = v := by
  have zero : r.mapMatrix (π • X) = 0 := by
    ext j s
    change r (π * X j s) = 0
    rw [map_mul,H.red,zero_mul]
  have step : π^(q+1) • X = π^q • π • X := by rw [pow_succ,mul_smul]
  rw [MonoidHom.comp_apply,Subgroup.subtype_apply,step,top i _,zero,
    Matrix.mul_zero,trace_zero,Duality.zero H.plus,Units.val_one,one_smul]

variable [TopologicalSpace G] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] [Finite I] [Nonempty J] [IsAlgClosed k]
    [IsTopologicalRing F] [CompactSpace O]
    (orders : ∀ N : OpenNormalSubgroup P,
      (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))

include H orders sm in
theorem refined (unip : D.Unipotent U) (nv : v ≠ 0) (reg : ∀ i, Function.Injective (d i))
    (top : D.Highest ψ₀ r ρ v d) :
    ∃ (η : P →* kˣ) (w : V) (a : I → J → F), w ≠ 0 ∧ Eigen (ρ.comp P.subtype) η w ∧
      IsLocallyConstant η ∧ Nonempty (DiagonalType P U η O ψ (π^(q+1)).val a B) := by
  let μ := ρ.comp P.subtype
  have lc (x : V) : IsLocallyConstant (fun g => μ g x) :=
    (sm x).comp_continuous continuous_subtype_val
  have deep := D.deepest H top
  obtain ⟨θ,_,⟨y,ny,ey⟩,same⟩ := refine_character μ orders lc v nv
    (fun x z => D.equal_on deep (D.commute x z))
  have trivial (i : I) (X : Matrix J J O) : θ (D.block i (π^(q+1) • X)) = 1 :=
    same _ _ ((deep i X).trans (by rw [Units.val_one,one_smul]))
  choose C a _ _ regular formula using fun i =>
    H.diagonal_character q (d i) (reg i) (fun X => θ (D.block i X))
      (D.char_add deep θ same i) (trivial i) (fun X => same _ _ (top i X))
  obtain ⟨η,w,nw,ew,hη⟩ := D.conjugate_eigen (ρ := ρ) C ny ey
  have cont : IsLocallyConstant η := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (lc w) z] with x e
    exact Units.ext (smul_left_injective k nw ((ew x).symm.trans (e.trans (ew z))))
  exact ⟨η,w,_,nw,ew,cont,D.diagonal_type (H.nonzero_level q) unip H.add regular
    (fun i X => (hη i X).trans (formula i X))⟩

include H orders sm in
theorem regular_jacquet (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (unip : D.Unipotent U)
    (contract : ∀ S : Set U, S.Finite → ∃ g : G, ∀ u ∈ S, g * u.val * g⁻¹ ∈ P)
    (nv : v ≠ 0) (reg : ∀ i, Function.Injective (d i))
    (top : D.Highest ψ₀ r ρ v d) :
    ∃ w, w ≠ 0 ∧ Occurs (ρ.comp U.subtype) 1 w := by
  obtain ⟨η,w,a,nw,ew,lc,⟨diag⟩⟩ := D.refined H orders sm unip nv reg top
  exact ⟨w,nw,jacquet diag val H.add H.conductor (H.deep q) orders contract lc ρ sm w nw ew⟩

end Blocks
end ACSP.Picard
