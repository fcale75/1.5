import ACSP.WeilAtDetection
import ACSP.FromCoherent

/-! # The local Weil tower from the two opposite evaluations at the same place -/
namespace ACSP.Arithmetic
open Topology Filter Kernel OddTower Sp Sp.Parameter Inversion
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G k N Z : Type} [Group R] [Group G] [Field k] [CharP k 2]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G} {U : OpenSubgroup G} {U₀ : Subgroup G}
    [Group.FG (lattice ρ U)] {D : Evaluation k N Z} {A : Inversion.Action D R}

variable {K : Type} [Group K] {w : U.toSubgroup →* K}
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    {P I : Type} [NontriviallyNormedField P] [CharZero P] [IsUltrametricDist P]
    [ProperSpace P] [Fintype I] [DecidableEq I] [NeBot (𝓝[≠] (0 : I → P))]
    {ι : GroupSp I P →* G}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}
    {F : Test k I P →ₗ[k] Z} {φ : Test k I P}
    {ψ : Multiplicative P →* kˣ} {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}

set_option maxHeartbeats 900000 in
theorem from_local_evaluation (S : Levels.Chain K) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cont : Continuous w) (surj : Function.Surjective w)
    (B : A.Factor ρ U ι ω F) (ker : outside U w ≤ B.π.ker) (M : Weil.Model P (I → P) ω)
    (eval : M.val φ = φ.val) (one : φ.val 0 = 1) (even : ω M.J φ = φ)
    (y : Test k I P) (r : A.Δ) {c : k} (nz : c ≠ 0)
    (value : D.Value (A.middle r).toLinearMap (F (M.difference y)) c)
    (s : U.toSubgroup) (fix : ω (B.π s.val) (M.difference y) = M.difference y)
    (sq : ρ r.val * (s.val^2)⁻¹ ∈ outside U w)
    (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    {l : ℕ} (decay : ‖(l:P)‖ < 1) (nk : (l:k) ≠ 0) :
    Occurs (ι := ι) S cp dense cont surj (B.transport (outside_le U w) ker).commute k := by
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  let L := outside U w
  have le := outside_le U w
  obtain ⟨T,h,real⟩ := (B.transport le ker).theta cp
  let b := M.difference y
  let St := B.stabilizer b
  obtain ⟨χ,hχ⟩ := (B.level b).exists_character cp
  have sub : L ≤ St := B.contains le ker b
  let a : St := ⟨s.val,s.property,fix⟩
  have hr : ρ r.val ∈ St := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      St.mul_mem (sub sq) (St.pow_mem (show s.val ∈ St from a.property) 2)
  let u : St.comap (p ρ U) := ⟨j ρ U r.val,hr⟩
  have val : χ.val u = c := (hχ.value r.val hr).trans (A.computes value)
  have nonzero : T (M.difference y) ≠ 0 := by
    rw [← (hχ.deeper sub).unique (real b)]
    exact detected sub (properties ρ U cp dense).1 χ u (val ▸ nz) a sq
  unfold Occurs
  intro e act₀
  have onto := (properties ρ U cp dense).1
  have one' : M.val φ 0 = 1 := by rw [eval,one]
  have inj := h.injective_at_detection M onto one' even y nonzero
  have res : Function.Injective ((restrict (p ρ U) L).comp T) := fun _ _ eq =>
    inj (congrArg (invariants (GroupOf ρ U) (p ρ U).ker k).mkQ eq)
  have injT : Function.Injective T :=
    fun _ _ eq => res (congrArg (restrict (k := k) (p ρ U) L) eq)
  obtain ⟨big,large⟩ := infinite_ab _ res (M.infinite_dimensional one')
  let d := kernelEquiv ρ U cp
  refine ⟨⟨e.symm.toLinearMap.comp T,e.symm.injective.comp injT,?_,?_⟩,
    Infinite.of_injective (abEquiv d).symm (abEquiv d).symm.injective,
    Infinite.of_injective d.symm d.symm.injective⟩
  · intro x z eq
    apply inj
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] using eq
  intro R _ _ σ χ smooth nontriv ω' cov'
  obtain ⟨a,rfl⟩ := all_characters cov cov' nt (reduce_ne σ decay nk smooth nontriv) φ one
  refine ⟨a,fun g z => ?_⟩
  change e.symm (T (ω (change a g) z)) = e.symm (act k onto h.commute
    (ι.rangeRestrict (change a g)) (e (e.symm (T z))))
  rw [e.apply_symm_apply,h.equiv_act onto]

end
end ACSP.Arithmetic
