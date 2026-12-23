import ACSP.HurwitzSimpleProjection

/-!
# One even coordinate suffices

Every nonzero submodule contains the image of one of two dual
modules. If the second is excluded and the first has a unique
nonzero image, a coordinate detecting that image is injective.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation Weil
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

variable {W : Type} [AddCommGroup W] [Module k W] (υ : G →* W ≃ₗ[k] W)

def Coordinates (Y : Type) [AddCommGroup Y] [Module k Y] : Prop :=
  ∀ x : P, x ≠ 0 → ∃ (α : G →* Y ≃ₗ[k] Y) (b : P →ₗ[k] Y),
    (∀ g v, b (σ g v) = α g (b v)) ∧ b x ≠ 0 ∧
    ∀ T, Stable α T → T ≠ ⊥ → Source τ α T ∨ Source υ α T

def Excluded : Prop :=
  ∀ f : Dual k V →ₗ[k] P, Intertwines τ σ f → f = 0

def UniqueImage : Prop :=
  ∀ f h : Dual k V →ₗ[k] P, Intertwines τ σ f → Intertwines τ σ h →
    f ≠ 0 → h ≠ 0 → f.range = h.range

variable [FiniteDimensional k P] (coords : Coordinates τ σ υ Y)

include coords in
theorem contains (U : Submodule k P) (st : Stable σ U) (nz : U ≠ ⊥) :
    Source τ σ U ∨ Source υ σ U := by
  obtain ⟨T,sub,min⟩ := minimal_subspace σ U st nz
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot min.2.1
  obtain ⟨α,b,act,ne,essential⟩ := coords x nx
  have ht : Stable α (T.map b) := by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,min.1 g _ hv,act g v⟩
  have nonzero : T.map b ≠ ⊥ := by
    intro eq
    have m : b x ∈ T.map b := ⟨x,hx,rfl⟩
    rw [eq] at m
    exact ne m
  rcases essential _ ht nonzero with a|a
  · obtain ⟨f,hf,nf,s⟩ := source_of_image τ σ α b act T min ⟨x,hx,ne⟩ a
    exact .inl ⟨f,hf,nf,s.trans sub⟩
  obtain ⟨f,hf,nf,s⟩ := source_of_image υ σ α b act T min ⟨x,hx,ne⟩ a
  exact .inr ⟨f,hf,nf,s.trans sub⟩

omit [FiniteDimensional k P] in
theorem absent (no : Excluded τ σ) (U : Submodule k P) : ¬ Source τ σ U := by
  rintro ⟨f,hf,nf,_⟩
  exact nf (no f hf)

include coords in
theorem trivial_part (a : Excluded τ σ) (b : Excluded υ σ) : Subsingleton P := by
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  by_contra ne
  have nz : (⊤ : Submodule k P) ≠ ⊥ := fun e => ne
    (show x-y ∈ (⊥ : Submodule k P) from e ▸ (show x-y ∈ (⊤ : Submodule k P) from trivial))
  exact (contains τ σ υ coords ⊤ (fun _ _ _ => trivial) nz).elim
    (absent τ σ a _) (absent υ σ b _)

include coords in
theorem one_projection [Nontrivial P] (a : UniqueImage τ σ) (b : Excluded υ σ) :
    ∃ (α : G →* Y ≃ₗ[k] Y) (f : P →ₗ[k] Y),
      Function.Injective f ∧ (∀ g v, f (σ g v) = α g (f v)) ∧
      ∀ T, Stable α T → T ≠ ⊥ → Source τ α T ∨ Source υ α T := by
  have src (T : Submodule k P) (st : Stable σ T) (nz : T ≠ ⊥) :=
    (contains τ σ υ coords T st nz).resolve_right (absent υ σ b _)
  obtain ⟨u,hu,nu,_⟩ := src ⊤ (fun _ _ _ => trivial) top_ne_bot
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show u.range ≠ ⊥ from mt LinearMap.range_eq_bot.mp nu)
  obtain ⟨α,f,act,ne,essential⟩ := coords x nx
  refine ⟨α,f,?_,act,essential⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra nz
  have st : Stable σ f.ker := by
    intro g v hv
    rw [LinearMap.mem_ker,act,LinearMap.mem_ker.mp hv,map_zero]
  obtain ⟨v,hv,nv,sub⟩ := src _ st nz
  rw [a _ _ hu hv nu nv] at hx
  exact ne (LinearMap.mem_ker.mp (sub hx))

include coords in
theorem upper [FiniteDimensional k Y] (a : UniqueImage τ σ) (b : Excluded υ σ) :
    finrank k P ≤ finrank k Y := by
  cases subsingleton_or_nontrivial P with
  | inl h => rw [Module.finrank_zero_iff.mpr h]; exact Nat.zero_le _
  | inr h =>
    obtain ⟨_,f,inj,_⟩ := one_projection τ σ υ coords a b
    exact LinearMap.finrank_le_finrank_of_injective inj

end
end ACSP.Hurwitz.FixedLine
