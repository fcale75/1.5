import ACSP.OctonionPerturbation

/-! # A common intermediate vector of prescribed length -/
namespace ACSP.Cayley.Composition
open Module Double Filter Topology
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] [Nontrivial O] (M : Composition K O)
local notation "q" => M.polarPure

variable (dim : finrank K O = 8) (nd : M.Nondegenerate)

def commonPlane (x y : O) : Prop :=
  ∃ P : M.Pair, P.a ≠ 0 ∧ P.b ≠ 0 ∧
    x ∈ LinearMap.range P.map ∧ y ∈ LinearMap.range P.map

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem gram_plane {x y z : O} (e : M.pure x = 0 ∨ x = z)
    (ny : M.norm (M.pure y) ≠ 0) (gram : M.pureGram z y ≠ 0) : M.commonPlane x y := by
  have nz : M.norm (M.second y z) ≠ 0 := by
    intro zero
    have g : M.pureGram z y = M.pureGram y z := by
      rw [pureGram,pureGram,M.polar_sym y z,mul_comm]
    exact gram (by rw [g,M.gram_second ny,zero,mul_zero])
  let P := M.generators y z ny
  refine ⟨P,neg_ne_zero.mpr ny,neg_ne_zero.mpr nz,?_,M.first_mem y z ny⟩
  rcases e with eq|rfl
  · rw [pure,sub_eq_zero] at eq
    exact eq.symm ▸ P.scalar_mem (M.re x)
  exact M.second_mem y x ny

include dim nd in
theorem common_neighbor (x y : O) (a : K) (start : ∃ z : O, M.norm z = a-1) :
    ∃ z : O, (∃ c : K, c^2 + M.norm z = a) ∧ M.commonPlane x z ∧ M.commonPlane y z := by
  have choose (w : O) : ∃ t, M.pure t ≠ 0 ∧ (M.pure w = 0 ∨ w = t) := by
    by_cases h : M.pure w = 0
    · obtain ⟨t,n,_⟩ := M.pure_perp dim 0
      exact ⟨t,n,.inl h⟩
    exact ⟨w,h,.inr rfl⟩
  obtain ⟨u,nu,hx⟩ := choose x
  obtain ⟨v,nv,hy⟩ := choose y
  obtain ⟨z,hz⟩ := start
  let p := fun t : O => ∃ c : K, c^2 + M.norm t = a
  have near (t : O) (h : a - M.norm t ≠ 0) (ht : p t) : ∀ᶠ r in 𝓝 t, p r := by
    obtain ⟨c,hc⟩ := ht
    have ct : Continuous (fun r => a - M.norm r) := continuous_const.sub M.norm_continuous
    filter_upwards [(ct.tendsto t).eventually (LocalPower.square_near h)] with r hr
    obtain ⟨s,_,eq⟩ := hr
    refine ⟨c*s,?_⟩
    change a - M.norm r = (a - M.norm t) * s^2 at eq
    rw [mul_pow,show c^2 = a-M.norm t from eq_sub_of_add_eq hc,← eq,sub_add_cancel]
  let f := fun z => a - M.norm z
  have cf : Continuous f := continuous_const.sub M.norm_continuous
  have init : f z ≠ 0 := by simp [f,hz]
  have root : p z := ⟨1,by rw [hz]; ring⟩
  obtain ⟨b,⟨pb,nb⟩,gb⟩ := perturb_quadratic (M.pureGram u) (M.nonzero_gram dim nd nu)
    (M.gram_parallelogram u) ((near z init root).and (cf.continuousAt.eventually_ne init))
  obtain ⟨c,⟨⟨pc,nc⟩,gc⟩,hc⟩ := perturb_quadratic (M.pureGram v) (M.nonzero_gram dim nd nv)
    (M.gram_parallelogram v) (((near b nb pb).and (cf.continuousAt.eventually_ne nb)).and
      ((M.gram_continuous u).continuousAt.eventually_ne gb))
  obtain ⟨t,⟨⟨pt,gt⟩,ht⟩,nt⟩ := perturb_quadratic (fun z => q z z) (M.nonzero_pure_norm dim nd)
    (M.polar_parallelogram) (((near c nc pc).and
      ((M.gram_continuous u).continuousAt.eventually_ne gc)).and
      ((M.gram_continuous v).continuousAt.eventually_ne hc))
  rw [M.polar_self] at nt
  exact ⟨t,pt,M.gram_plane hx nt gt,M.gram_plane hy nt ht⟩

end
end ACSP.Cayley.Composition
