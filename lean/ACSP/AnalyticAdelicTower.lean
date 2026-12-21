import ACSP.AnalyticAdelicQuotient

/-! # Ordinary cohomology with fixed level away from the split prime -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top
variable [IsTopologicalGroup H] (ι : Γ →* H) (D : Type) [TopologicalSpace D] [MulAction Γ D]
    (e : H ≃ₜ* R × GroupAt ℚ_[t] I) (U : OpenSubgroup R) (cp : IsCompact (U : Set R))
    {V W L : LocalLevel t I} {a b c : GroupAt ℚ_[t] I}
local notation "K" V:max => levelAt e U cp V
local notation "X" V:max => BettiTower.points (analyticTower ι D) (levelAt e U cp V)
local notation "g" a:max => localElement e a

omit [IsTopologicalGroup H] in
theorem permits_local (h : V.allows W a) : (K V).permits (K W) (g a) := by
  intro u hu
  change e ((e.symm (1,a))⁻¹*u*e.symm (1,a)) ∈ U.toSubgroup.prod W.group
  rw [map_mul,map_mul,map_inv,e.apply_symm_apply,Subgroup.mem_prod]
  simpa only [Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,inv_one,one_mul,mul_one]
    using And.intro (show (e u).1 ∈ U.toSubgroup from hu.1) (h (e u).2 hu.2)

def analyticMap (h : V.allows W a) : C(X V,X W) :=
  (analyticTower ι D).shift _ _ (g a) (permits_local e U cp h)

theorem analytic_fix (h : V.allows V a) (ha : a ∈ V.group) :
    analyticMap ι D e U cp h = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨⟨x,d⟩,rfl⟩ := Quotient.exists_rep z
  apply Quotient.sound
  refine ⟨1,g a,?_,?_,(one_smul Γ d).symm⟩
  · change e (e.symm (1,a)) ∈ U.toSubgroup.prod V.group
    rw [e.apply_symm_apply]
    exact ⟨U.one_mem,ha⟩
  change x * (g a) = ι 1 * x * (g a)
  rw [map_one,one_mul]

theorem analytic_comp (h : V.allows W a) (j : L.allows V b) (p : L.allows W c)
    (eq : b*a = c) :
    (analyticMap ι D e U cp h).comp (analyticMap ι D e U cp j) = analyticMap ι D e U cp p := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨⟨x,d⟩,rfl⟩ := Quotient.exists_rep z
  exact congrArg (fun y => Quotient.mk (adelicRelation ι D (K W).group) (y,d))
    (show x * (g b) * (g a) = x * (g c) by rw [mul_assoc,← map_mul,eq])

def analyticCohomology (k : Type) [Field k] :
    LocalTower t I k (fun V => H1 (X V) k) where
  pull h := pullback (analyticMap ι D e U cp h) k
  fix := by
    intro V a h ha x
    rw [analytic_fix ι D e U cp h ha,pull_identity]
  comp := by
    intro V W L a b c h j p eq x
    rw [pull_twice,analytic_comp ι D e U cp h j p eq]

end
end ACSP.Picard.Sim.Ball.DoubleCosets
