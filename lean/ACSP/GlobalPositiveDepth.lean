import ACSP.GlobalDepthAttachment

/-! # Detecting positive depth with a single global vector -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero ClassSet Weil
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
    {E : Type} [AddCommGroup E] [Module k E] {τ : Dˣ →* E ≃ₗ[k] E}
    {d : Dˣ} {n : ℕ}

open Detection
variable {A X : Type} [Group A] [TopologicalSpace A] [AddCommGroup X] [Module k X]
    {j : Factor Dˣ A} {σ : A →* X ≃ₗ[k] X}

open Picard

omit [TopologicalSpace A] in
theorem global_trivial_beyond
    (ir : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {r : ℚ} (hr : r ∈ depthSet C (σ.comp j.incl)) {u : Dˣ} (hu : beyond C r u) :
    σ (j.incl u) = 1 := by
  obtain ⟨_,x,nx,fix⟩ := hr
  let W : Submodule k X := {
    carrier := {z | ∀ a : Dˣ, beyond C r a → σ (j.incl a) z = z}
    zero_mem' := fun _ _ => map_zero _
    add_mem' := fun {z w} hz hw a ha => by rw [map_add,hz a ha,hw a ha]
    smul_mem' := fun c z hz a ha => by rw [map_smul,hz a ha] }
  have st : Stable σ W := by
    intro g z hz a ha
    change σ (j.incl a) (σ g z) = σ g z
    have eq : g⁻¹ * j.incl a * g = j.incl ((j.proj g)⁻¹*a*j.proj g) := by
      simpa only [map_inv,inv_inv] using j.conjugate_incl g⁻¹ a
    rw [← LinearEquiv.mul_apply,← map_mul,
      show j.incl a * g = g * (g⁻¹ * j.incl a * g) by group,eq,map_mul,
      LinearEquiv.mul_apply,hz _ (beyond_conjugate C ha _)]
  have full := ir W st ((Submodule.ne_bot_iff _).mpr ⟨x,fix,nx⟩)
  apply LinearEquiv.ext
  intro y
  have mem : y ∈ W := by rw [full]; trivial
  exact mem u hu

theorem global_positive_depth [IsUltrametricDist D] [ProperSpace D]
    (norm : ∀ x, ‖x‖ = C.absolute x)
    (ci : Continuous j.incl) (sm : Smooth σ)
    (ir : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {a : Dˣ} (ha : a ∈ principalUnits D) (move : σ (j.incl a) ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ IsLeast (depthSet C (σ.comp j.incl)) ((n:ℚ)/2) := by
  have ex : ∃ x : X, σ (j.incl a) x ≠ x := by
    by_contra! h
    exact move (LinearEquiv.ext h)
  obtain ⟨x,hx⟩ := ex
  have nz : x ≠ 0 := fun e => hx (by rw [e,map_zero])
  have cp := (compact_principal_units D).inter_right
    (((sm x).comp_continuous ci).isOpen_fiber x).isClosed_compl
  have ct : Continuous (fun d : Dˣ => ‖d.val-1‖) :=
    (Units.continuous_val.sub continuous_const).norm
  obtain ⟨d,⟨pd,nd⟩,small⟩ := cp.exists_isMinOn ⟨a,ha,hx⟩ ct.continuousOn
  change σ (j.incl d) x ≠ x at nd
  have closer (u : Dˣ) (h : ‖u.val-1‖ < ‖d.val-1‖) : σ (j.incl u) x = x := by
    by_contra bad
    exact h.not_ge (small (a := u) ⟨lt_trans h pd,bad⟩)
  have last : LastUnit (σ.comp j.incl) d := by
    refine ⟨pd,fun e => nd (by change (σ.comp j.incl) d x = x; rw [e]; rfl),?_⟩
    intro u hu
    suffices fix : ∀ y, σ (j.incl u) y = y from LinearEquiv.ext fix
    let W : Submodule k X := {
      carrier := {z | ∀ b : Dˣ, ‖b.val-1‖ < ‖d.val-1‖ → σ (j.incl b) z = z}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {z w} hz hw b hb => by rw [map_add,hz b hb,hw b hb]
      smul_mem' := fun c z hz b hb => by rw [map_smul,hz b hb] }
    have st : Stable σ W := by
      intro g z hz b hb
      change σ (j.incl b) (σ g z) = σ g z
      have eq : g⁻¹ * j.incl b * g = j.incl ((j.proj g)⁻¹*b*j.proj g) := by
        simpa only [map_inv,inv_inv] using j.conjugate_incl g⁻¹ b
      rw [← LinearEquiv.mul_apply,← map_mul,
        show j.incl b * g = g * (g⁻¹ * j.incl b * g) by group,eq,map_mul,
        LinearEquiv.mul_apply,hz]
      let t := j.proj g
      have h : (t⁻¹*b*t).val - 1 = t.inv * (b.val-1) * t.val := by
        rw [Units.val_mul,Units.val_mul,mul_sub,sub_mul,mul_one,t.inv_val]
        rfl
      rw [h,norm_mul,norm_mul,mul_right_comm,← norm_mul,t.inv_val,norm_one,one_mul]
      exact hb
    have full := ir W st ((Submodule.ne_bot_iff _).mpr ⟨x,closer,nz⟩)
    intro y
    have mem : y ∈ W := by rw [full]; trivial
    exact mem u hu
  obtain ⟨n,pos,level⟩ := last_exponent C norm last
  refine ⟨n,pos,⟨by positivity,x,nz,?_⟩,?_⟩
  · rintro u ⟨i,hi,gt⟩
    apply closer
    have lt : n < i := by exact_mod_cast (show (n:ℚ) < i by linarith)
    rw [← reduced_lt C norm,hi,level,WithZero.exp_lt_exp]
    omega
  · intro r hr
    by_contra! h
    exact last.moves (global_trivial_beyond C ir hr ⟨n,level,by linarith⟩)

end
end ACSP.OddDivision
