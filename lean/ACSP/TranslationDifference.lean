import ACSP.MinimalFunctions

/-!
# Differences of translates on a definite quotient

If every difference at the auxiliary split place were constant,
those constants would define a character of the local group with
values in the additive group of the coefficient field.
-/
namespace ACSP.Balls
open ClassSet Weil Filter Topology
noncomputable section
variable {T G K k : Type} [Group T] [Group G] [Group K] [Field k]

theorem relations_translate {Y : Type} [AddCommGroup Y] [Module k Y]
    {i : G →* T} {ω : G →* Y ≃ₗ[k] Y} {y : Y} {f : T → k}
    (hf : f ∈ relations i ω y) {t : T} (comm : ∀ g, Commute (i g) t) :
    right k t f ∈ relations i ω y := by
  intro s a zero x
  convert hf s a zero (x*t) using 1
  apply Finset.sum_congr rfl
  intro g _
  change a g * f (x*i g*t) = _
  rw [mul_assoc,(comm g).eq,← mul_assoc]

variable [TopologicalSpace T] [IsTopologicalGroup T] {Δ : Subgroup T} {b : T → k}

def functions (k : Type) [Field k] (Δ : Subgroup T) : Submodule k (T → k) where
  carrier := {f | IsLocallyConstant f ∧ ∀ δ ∈ Δ, ∀ t, f (δ*t) = f t}
  zero_mem' := ⟨IsLocallyConstant.const _,fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1,fun δ h t => by simp only [Pi.add_apply,hf.2 δ h,hg.2 δ h]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.comp (c • ·),fun δ h t => by simp only [Pi.smul_apply,hf.2 δ h]⟩

theorem translate (hb : b ∈ functions k Δ) (t : T) : right k t b ∈ functions k Δ := by
  refine ⟨hb.1.comp_continuous (continuous_id.mul continuous_const),?_⟩
  intro δ h x
  change b (δ*x*t) = b (x*t)
  rw [mul_assoc,hb.2 δ h]

theorem orbit_lc [TopologicalSpace K] (compact : CompactClasses Δ)
    (hb : b ∈ functions k Δ) {j : K →* T} (cont : Continuous j) :
    IsLocallyConstant (fun g => action k j g b) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ct : Continuous (fun h => (j g)⁻¹ * j h) := continuous_const.mul cont
  filter_upwards [(ct.tendsto g).eventually ((compact.open_periods hb.1 hb.2).eventually_mem
    (show (j g)⁻¹ * j g ∈ (periods b : Set T) by simp))] with h hh
  funext x
  change b (x * j h) = b (x * j g)
  simpa [mul_assoc] using (show b (x * j g * ((j g)⁻¹ * j h)) = b (x * j g) from hh (x * j g))

omit [IsTopologicalGroup T] in
theorem moving_difference [Group.IsPerfect G] (hb : b ∈ functions k Δ) (var : Varies b)
    {i : G →* T} (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g}) :
    ∃ g, Varies (right k (i g) b - b) := by
  by_contra! h
  have eq (g : G) (t : T) : b (t*i g) - b t = b (i g) - b 1 := by
    by_contra bad
    exact h g ⟨t,1,by simpa [right] using bad⟩
  let d : G →* Multiplicative k := {
    toFun g := Multiplicative.ofAdd (b (i g) - b 1)
    map_one' := by simp
    map_mul' := by
      intro g h
      apply Multiplicative.toAdd.injective
      change b (i (g*h)) - b 1 = (b (i g) - b 1) + (b (i h) - b 1)
      rw [map_mul,← eq h (i g)]
      abel }
  have fixed (g : G) : b (i g) = b 1 := by
    have hd : d g = 1 := Abelianization.commutator_subset_ker d Group.IsPerfect.mem_commutator
    exact sub_eq_zero.mp (congrArg Multiplicative.toAdd hd)
  have same (t : T) : b t = b 1 := by
    obtain ⟨_,hz,δ,hδ,g,rfl⟩ := strong.inter_open_nonempty _
      (hb.1.isOpen_fiber (b t)) ⟨t,rfl⟩
    exact (show b (δ*i g) = b t from hz).symm.trans ((hb.2 δ hδ _).trans (fixed g))
  obtain ⟨t,u,ne⟩ := var
  exact ne ((same t).trans (same u).symm)

end
end ACSP.Balls
