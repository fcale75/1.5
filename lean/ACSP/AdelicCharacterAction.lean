import ACSP.CentralAbelian
import ACSP.FiniteInvertedAction

/-! # Prime-order invariance with a topologically perfect adelic group

The difference of two translates at the next exponent defines a
locally constant homomorphism. Inner conjugation is trivial on the
abelianization, so this homomorphism descends to the adelic group.
Density of its commutator subgroup suffices.
-/
namespace ACSP.Kernel
open Topology Characters
attribute [local instance] conjugation conjugation_continuous action
noncomputable section
variable {E G : Type} [Group E] [Group G] [TopologicalSpace E] [IsTopologicalGroup E]
    [TopologicalSpace G] [IsTopologicalGroup G] (π : E →* G)
    (onto : Function.Surjective π) (op : IsOpenMap π) (perf : Dense (commutator G : Set G))

include onto op perf in
theorem difference_trivial (f : Ab π.ker →+ Tor) (lc : IsLocallyConstant f)
    (hd : ∀ (g h : E) (x : Ab π.ker), f (g • h • x) - f (h • x) = f (g • x) - f x) :
    Fixed E f := by
  intro g x
  let d : E →* Multiplicative Tor := MonoidHom.mk'
    (fun a : E => Multiplicative.ofAdd (f (a • x) - f x)) (by
      intro u v
      rw [mul_smul,← ofAdd_add,← hd u v x,sub_add_sub_cancel])
  have le : π.ker ≤ d.ker := by
    intro a ha
    obtain ⟨y,rfl⟩ := q_surject x
    have e : a • Additive.ofMul (q π.ker y) = Additive.ofMul (q π.ker y) := by
      change q π.ker ((⟨a,ha⟩ : π.ker) * y * (⟨a,ha⟩ : π.ker)⁻¹) = q π.ker y
      rw [map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul]
    change Multiplicative.ofAdd (f (a • _) - f _) = 1
    rw [e,sub_self]
    rfl
  have ct : Continuous (fun a : E => a • x) := by
    obtain ⟨y,rfl⟩ := q_surject x
    exact (show Continuous (q π.ker) from QuotientGroup.continuous_mk).comp
      (show Continuous (fun a : E => a • y) from
        Continuous.subtype_mk ((continuous_id.mul continuous_const).mul continuous_id.inv) _)
  have od : IsOpen (d.ker : Set E) := by
    have l : IsLocallyConstant d :=
      (lc.comp_continuous ct).comp (fun z => Multiplicative.ofAdd (z - f x))
    exact l.isOpen_fiber 1
  let H : OpenSubgroup G := ⟨d.ker.map π,op _ od⟩
  have sub : commutator G ≤ H.toSubgroup := by
    rw [commutator_def,← MonoidHom.range_eq_top.mpr onto]
    rw [← Subgroup.map_top,← Subgroup.map_commutator]
    exact Subgroup.map_mono (Abelianization.commutator_subset_ker d)
  obtain ⟨b,hb,eq⟩ := (closure_minimal (show (commutator G : Set G) ⊆ H from sub)
    H.isClosed (perf (π g)) : π g ∈ d.ker.map π)
  have k := MonoidHom.mem_ker.mp (le (show b⁻¹*g ∈ π.ker by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel]))
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp hb,inv_one,one_mul] at k
  exact sub_eq_zero.mp (Multiplicative.ofAdd.injective k)

variable [NonarchimedeanGroup π.ker] [CompactSpace π.ker]

include onto op perf in
theorem central_of_adelic (vanish : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters E π.ker (ZMod ℓ)) :
    ∀ (g : E) (x : π.ker), q π.ker (g • x) = q π.ker x := by
  have : ContinuousConstSMul E (Ab π.ker) := induced_continuous
  have : T2Space (Ab π.ker) := hausdorff
  have : NonarchimedeanAddGroup (Ab π.ker) := open_basis
  have prime := prime_of_mod_p E (fixed_on_quotient vanish)
  have aux (n : ℕ) (pos : 0 < n) (f : Ab π.ker →+ Tor) (lc : IsLocallyConstant f)
      (ord : ∀ x, n • f x = 0) : Fixed E f := by
    induction n using Nat.strong_induction_on generalizing f with
    | h n ih =>
      by_cases one : n = 1
      · simp only [one,one_smul] at ord
        exact fun g x => (ord _).trans (ord x).symm
      obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd one
      have mp := Nat.pos_of_mul_pos_left pos
      have lt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt mp
      have fixed := ih m lt mp (p • f) (lc.comp (p • ·)) (by
        intro y
        change m • p • f y = 0
        rw [← mul_smul,Nat.mul_comm,ord])
      apply difference_trivial π onto op perf f lc
      intro g
      let d := f.comp (DistribMulAction.toAddEquiv (Ab π.ker) g).toAddMonoidHom - f
      have ld : IsLocallyConstant d := (lc.comp_continuous (continuous_const_smul g)).sub lc
      apply prime p hp d ld
      intro y
      change p • (f (g • y) - f y) = 0
      rw [smul_sub,sub_eq_zero]
      exact fixed g y
  intro g x
  apply Additive.ofMul.injective
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨f,lc,nz⟩ := separate ne
  let _ : Finite f.range := lc.range_finite
  have inv := aux (Nat.card f.range) Nat.card_pos f lc (fun a =>
    congrArg Subtype.val (show Nat.card f.range • f.rangeRestrict a = 0 from card_nsmul_eq_zero'))
  exact nz ((map_sub f _ _).trans (sub_eq_zero.mpr (inv g (Additive.ofMul (q π.ker x)))))

end
end ACSP.Kernel
