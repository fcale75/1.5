import ACSP.DihedralQuotient
import ACSP.AbelianDegreeOne

/-! # Detecting the nontrivial abelian quotient with an affine sign -/
namespace ACSP.Arithmetic
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {C A R G : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CommGroup A] [Group R] [Group G] [TopologicalSpace G]

theorem same_character (κ : C →* A) (lc : IsLocallyConstant κ) {x y : C}
    (eq : q C x = q C y) : κ x = κ y := by
  have le : (commutator C).topologicalClosure ≤ κ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker κ)
      (lc.isClosed_fiber 1)
  have e := MonoidHom.mem_ker.mp (le (QuotientGroup.eq_iff_div_mem.mp eq))
  rwa [map_div,div_eq_one] at e

theorem AbelianDichotomy.of_sign {ρ : R →* G} (h : AbelianDichotomy ρ C)
    (κ : C →* ℤˣ) (lc : IsLocallyConstant κ) (x : C) (neg : κ x = -1) :
    Nonempty (Ab C ≃ₜ+ ZMod 2) := by
  apply h.iso.mpr
  apply h.order.mp
  rcases (Nat.dvd_prime Nat.prime_two).mp h.bound with one | two
  · have e : Additive.ofMul (q C x) = Additive.ofMul (q C 1) :=
      (Nat.card_eq_one_iff_unique.mp one).1.elim _ _
    have bad := same_character κ lc (x := x) (y := 1) (Additive.ofMul.injective e)
    rw [neg,map_one] at bad
    exact ((by decide : (-1 : ℤˣ) ≠ 1) bad).elim
  exact two

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {ρ : R →* G}
    {U : OpenSubgroup G}

theorem PrimeInvariance.fixes_sign (h : PrimeInvariance ρ U) (cp : IsCompact (U : Set G))
    (κ : (p ρ U).ker →* ℤˣ) (lc : IsLocallyConstant κ)
    (g : GroupOf ρ U) (x : (p ρ U).ker) : κ (g • x) = κ x :=
  same_character κ lc (h.central cp g x)

end
end ACSP.Arithmetic
