import ACSP.HurwitzLineLift
import ACSP.WeilCore

/-!
# Detecting a simple submodule by one projection

Take a minimal nonzero invariant subspace inside a given submodule.
Any coordinate projection nonzero on that subspace is injective on
it, so maps to its image lift uniquely.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation Weil
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

variable {W : Type} [AddCommGroup W] [Module k W] (υ : G →* W ≃ₗ[k] W)

def Source (U : Submodule k P) : Prop :=
  ∃ f : Dual k V →ₗ[k] P, Intertwines τ σ f ∧ f ≠ 0 ∧ f.range ≤ U

def Minimal (U : Submodule k P) : Prop :=
  Stable σ U ∧ U ≠ ⊥ ∧ ∀ T ≤ U, Stable σ T → T ≠ ⊥ → T = U

theorem minimal_subspace [FiniteDimensional k P] (U : Submodule k P)
    (stable : Stable σ U) (nz : U ≠ ⊥) : ∃ T ≤ U, Minimal σ T := by
  classical
  have ex : ∃ n : ℕ, ∃ T ≤ U, Stable σ T ∧ T ≠ ⊥ ∧ finrank k T = n :=
    ⟨_,U,le_rfl,stable,nz,rfl⟩
  obtain ⟨T,sub,st,nt,dim⟩ := Nat.find_spec ex
  refine ⟨T,sub,st,nt,?_⟩
  intro R le sr nr
  exact Submodule.eq_of_le_of_finrank_le le (dim.le.trans
    (Nat.find_min' ex ⟨R,le.trans sub,sr,nr,rfl⟩))

variable (α : G →* Y ≃ₗ[k] Y) (b : P →ₗ[k] Y) (act : ∀ g x, b (σ g x) = α g (b x))
    (T : Submodule k P) (min : Minimal σ T) (seen : ∃ x ∈ T, b x ≠ 0)

include min act seen in
theorem detected : Function.Injective (b.domRestrict T) := by
  have h : T ⊓ b.ker = ⊥ := by
    by_contra nz
    have eq := min.2.2 _ inf_le_left (fun g v hv => ⟨min.1 g v hv.1,by
      apply LinearMap.mem_ker.mpr
      rw [act,LinearMap.mem_ker.mp hv.2,map_zero]⟩) nz
    obtain ⟨x,hx,ne⟩ := seen
    exact ne (LinearMap.mem_ker.mp (show x ∈ T ⊓ b.ker from eq.symm ▸ hx).2)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have e : x.val ∈ T ⊓ b.ker := ⟨x.property,hx⟩
  rw [h] at e
  exact Subtype.ext e

include min act seen in
theorem source_of_image (src : Source τ α (T.map b)) : Source τ σ T := by
  obtain ⟨f,hf,nf,sub⟩ := src
  have inj := detected σ α b act T min seen
  obtain ⟨s,hs⟩ := (b.domRestrict T).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  let u := s.comp f
  have eq (l : Dual k V) : b (u l).val = f l := by
    obtain ⟨x,hx,e⟩ := sub (f.mem_range_self l)
    change b (s (f l)).val = f l
    rw [← e]
    have a : s (b x) = ⟨x,hx⟩ := LinearMap.congr_fun hs ⟨x,hx⟩
    rw [a]
  refine ⟨T.subtype.comp u,?_,?_,?_⟩
  · intro g l
    let z : T := ⟨σ g (u (pull τ g l)).val,min.1 g _ (u _).property⟩
    have e : z = u l := by
      apply inj
      change b (σ g (u (pull τ g l)).val) = b (u l).val
      rw [act,eq,eq,hf]
    exact congrArg Subtype.val e
  · intro zero
    apply nf
    apply LinearMap.ext
    intro l
    have h : (u l).val = 0 := LinearMap.congr_fun zero l
    rw [← eq,h,map_zero]
    rfl
  rintro _ ⟨l,rfl⟩
  exact (u l).property

end
end ACSP.Hurwitz.FixedLine
