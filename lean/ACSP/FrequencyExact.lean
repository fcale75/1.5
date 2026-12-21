import ACSP.DetectionFrequency

/-!
# Extending a frequency and exactness for inclusions

Start the maximal subspace argument with the relations already imposed
on the smaller group or on the subrepresentation. This proves extension
without a choice of filtration by compact opens.
-/
namespace ACSP.Frequency

variable {G H k V U : Type*} [Group G] [Group H] [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] (ρ : G →* V ≃ₗ[k] V)

theorem stable_relations (comm : ∀ a b, Commute (ρ a) (ρ b)) (i : H →* G) (χ : H →* kˣ)
    (g : G) (x : V) (hx : x ∈ relations (ρ.comp i) χ) :
    ρ g x ∈ relations (ρ.comp i) χ := by
  have sub : relations (ρ.comp i) χ ≤
      (relations (ρ.comp i) χ).comap (ρ g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,y⟩,rfl⟩
    change ρ g (ρ (i h) y - (χ h : k) • y) ∈ relations (ρ.comp i) χ
    rw [map_sub,map_smul,← LinearEquiv.mul_apply,(comm g _).eq,LinearEquiv.mul_apply]
    exact Submodule.subset_span ⟨(h,ρ g y),rfl⟩
  exact sub hx

theorem agree (χ : G →* kˣ) (W : Submodule k V) (le : relations ρ χ ≤ W)
    (x : V) (miss : x ∉ W) (g : G) (c : kˣ) (h : ρ g x - (c : k) • x ∈ W) :
    χ g = c := by
  have h' : ρ g x - (χ g : k) • x ∈ W := le (Submodule.subset_span ⟨(g,x),rfl⟩)
  have ne : W.mkQ x ≠ 0 := fun z => miss ((Submodule.Quotient.mk_eq_zero _).mp z)
  have hs : W.mkQ (ρ g x - (c : k) • x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  have ht : W.mkQ (ρ g x - (χ g : k) • x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h'
  rw [map_sub,map_smul,sub_eq_zero] at hs ht
  exact Units.ext (smul_left_injective k ne (ht.symm.trans hs))

variable [IsAlgClosed k]

theorem extend (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (i : H →* G) (χ : H →* kˣ) (x : V) (freq : Occurs (ρ.comp i) χ x) :
    ∃ ψ : G →* kˣ, ψ.comp i = χ ∧ Occurs ρ ψ x := by
  obtain ⟨ψ,W,sub,miss,le⟩ := detect_above ρ comm per x (relations (ρ.comp i) χ)
    (fun h => freq ((Submodule.Quotient.mk_eq_zero _).mpr h)) (stable_relations ρ comm i χ)
  refine ⟨ψ,?_,fun z => miss (le ((Submodule.Quotient.mk_eq_zero _).mp z))⟩
  ext h
  exact congrArg Units.val
    (agree ρ ψ W le x miss (i h) (χ h) (sub (Submodule.subset_span ⟨(h,x),rfl⟩)))

theorem exact_inclusion (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (σ : G →* U ≃ₗ[k] U) (f : U →ₗ[k] V) (inj : Function.Injective f)
    (equiv : ∀ g y, f (σ g y) = ρ g (f y)) (χ : G →* kˣ) (x : U) :
    Occurs σ χ x ↔ Occurs ρ χ (f x) := by
  constructor
  · intro freq
    let R := relations σ χ
    have avoid : f x ∉ R.map f := by
      rintro ⟨y,hy,e⟩
      exact freq ((Submodule.Quotient.mk_eq_zero _).mpr (inj e ▸ hy))
    have comm' (a b : G) : Commute (σ a) (σ b) := by
      apply LinearEquiv.ext
      intro y
      apply inj
      rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,equiv,equiv,equiv,equiv,
        ← LinearEquiv.mul_apply,(comm a b).eq,LinearEquiv.mul_apply]
    have stable (g : G) (z : V) (hz : z ∈ R.map f) : ρ g z ∈ R.map f := by
      obtain ⟨y,hy,rfl⟩ := hz
      exact ⟨σ g y,stable_relations σ comm' (MonoidHom.id G) χ g y hy,equiv g y⟩
    obtain ⟨ψ,W,sub,miss,le⟩ := detect_above ρ comm per _ _ avoid stable
    have eq : ψ = χ := by
      apply MonoidHom.ext
      intro g
      apply agree ρ ψ W le (f x) miss g
      apply sub
      exact ⟨σ g x - (χ g : k) • x,Submodule.subset_span ⟨(g,x),rfl⟩,
        by rw [map_sub,equiv,map_smul]⟩
    subst ψ
    exact fun z => miss (le ((Submodule.Quotient.mk_eq_zero _).mp z))
  · intro freq
    obtain ⟨l,ne,eq⟩ := (functional ρ χ _).mp freq
    refine (functional σ χ _).mpr ⟨l.comp f,ne,fun g y => ?_⟩
    rw [LinearMap.comp_apply,equiv,eq]
    rfl

/-- Scalar action on a partial quotient follows by testing all extensions
on the original vector. Apply this with c = 1 for the complementary
shears of Lemma 4.7. -/
theorem scalar_on_quotient (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (i : H →* G) (χ : H →* kˣ) (x : V) (a : G) (c : kˣ)
    (test : ∀ ψ : G →* kˣ, ψ.comp i = χ → Occurs ρ ψ x → ψ a = c) :
    (relations (ρ.comp i) χ).mkQ (ρ a x) = (c : k) • (relations (ρ.comp i) χ).mkQ x := by
  by_contra neq
  have freq : Occurs (ρ.comp i) χ (ρ a x - (c : k) • x) := by
    unfold Occurs
    rw [map_sub,map_smul]
    exact sub_ne_zero.mpr neq
  obtain ⟨ψ,extn,occ⟩ := extend ρ comm per i χ _ freq
  obtain ⟨l,ne,eq⟩ := (functional ρ ψ _).mp occ
  rw [map_sub,map_smul,eq,smul_eq_mul] at ne
  have nonzero : l x ≠ 0 := fun z => ne (by rw [z,mul_zero,mul_zero,sub_self])
  exact ne (by rw [test ψ extn ((functional ρ ψ _).mpr ⟨l,nonzero,eq⟩),sub_self])

omit [IsAlgClosed k] in
theorem smooth_of_occurs [TopologicalSpace G] {χ : G →* kˣ} {x : V}
    (freq : Occurs ρ χ x) (smooth : IsLocallyConstant (fun g => ρ g x)) :
    IsLocallyConstant χ := by
  obtain ⟨f,nz,eq⟩ := (functional ρ χ x).mp freq
  rw [IsLocallyConstant.iff_eventually_eq] at smooth ⊢
  intro a
  filter_upwards [smooth a] with b hb
  exact Units.ext (mul_right_cancel₀ nz ((eq b x).symm.trans
    ((congrArg f hb).trans (eq a x))))

open Filter Topology

omit [IsAlgClosed k] in
theorem periods_of_smooth [TopologicalSpace G] (t : ℕ) (ht : (t : k) ≠ 0)
    (lim : ∀ a : G, Tendsto (fun n : ℕ => a^(t^n)) atTop (𝓝 1))
    (smooth : ∀ x, IsLocallyConstant (fun a => ρ a x)) : LocalPeriods ρ := by
  intro a x
  obtain ⟨n,hn⟩ := ((lim a).eventually
    (((smooth x).isOpen_fiber x).eventually_mem (by simp))).exists
  exact ⟨t^n,by rw [Nat.cast_pow]; exact pow_ne_zero _ ht,hn⟩

end ACSP.Frequency
