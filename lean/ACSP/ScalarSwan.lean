import ACSP.TraceAtPrimes
import ACSP.ModTwoConductor

/-! # Swan exponents when all residual traces vanish

On wild inertia the actions are scalar. The fixed spaces depend only on
the kernel of the scalar character, equivalently of its square.
-/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

theorem scalar_fixed_vector {A : GL (Fin 2) k} (tr : A.val.trace = 0)
    (ord : ∃ m : ℕ, Odd m ∧ A ^ m = 1) (x : Fin 2 → k) :
    A.val *ᵥ x = x ↔ x = 0 ∨ A.val.det = 1 := by
  obtain ⟨a,ha⟩ := Inertia.scalar_of_odd_order (RingHom.id k) A tr ord
  rw [ha,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.det_smul,Fintype.card_fin,det_one,mul_one]
  constructor
  · intro h
    by_cases z : x = 0
    · exact Or.inl z
    have e : a = 1 := smul_left_injective k z (h.trans (one_smul k x).symm)
    exact Or.inr (by rw [e,one_pow])
  rintro (rfl|sq)
  · exact smul_zero _
  have h : (a-1)^2 = 0 := by
    rw [sub_sq,sq,CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,one_pow,one_add_one_eq_two,
      CharTwo.two_eq_zero]
  rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero h),one_smul]

theorem scalar_identity {A : GL (Fin 2) k} (tr : A.val.trace = 0)
    (ord : ∃ m : ℕ, Odd m ∧ A ^ m = 1) : A = 1 ↔ A.val.det = 1 := by
  refine ⟨fun h => by rw [h,Units.val_one,det_one],fun d => ?_⟩
  apply Units.ext
  rw [Units.val_one]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [one_mulVec]
  exact (scalar_fixed_vector tr ord _).mpr (Or.inr d)

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {s : ℕ} {α β : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k}

omit [CharP k 2] in
theorem Swan.of_fixed (sw : Swan α s)
    (eq : ∀ g ∈ wild K, ∀ x : Fin 2 → k, (α g).val *ᵥ x = x ↔ (β g).val *ᵥ x = x) :
    Swan β s := by
  obtain ⟨E,u,m,fd,gal,hz,nz,lt,mx,kill,stop,pos,sum⟩ := sw
  refine ⟨E,u,m,fd,gal,hz,nz,lt,mx,?_,stop,pos,sum.trans ?_⟩
  · intro g hg fix
    apply Units.ext
    rw [Units.val_one]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [one_mulVec]
    exact (eq g hg _).mp (by rw [kill g hg fix,Units.val_one,one_mulVec])
  apply Finset.sum_congr rfl
  intro i _
  have same : fixedColumns α (lowerWild E u i) = fixedColumns β (lowerWild E u i) := by
    ext x
    exact ⟨fun h g hg => (eq g hg.1 x).mp (h g hg),fun h g hg => (eq g hg.1 x).mpr (h g hg)⟩
  rw [same]

end
end ACSP.LocalInertia
