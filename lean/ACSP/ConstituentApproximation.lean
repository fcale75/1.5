import ACSP.DefiniteAutomorphic
import ACSP.ComplexConstituent
import ACSP.KirillovMotion

/-! # Triviality at one split place forces norm characters -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard Sp.Line Matrix
noncomputable section
variable {A T K : Type} [Group A] [Group T] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace T] {Γ : Subgroup A} {W : Submodule ℂ (A → ℂ)}
    {P : Type} [NontriviallyNormedField P]
    {e : T →* A} {i : SL P →* T} {Δ : Subgroup T}

theorem ComplexConstituent.trivial_of_split (c : ComplexConstituent Γ W)
    (ap : Approximation e i Δ Γ)
    (fix : ∀ g, Shear.restrict (regular A ℂ) W c.stable (e (i g)) = 1)
    (u : T) : Shear.restrict (regular A ℂ) W c.stable (e u) = 1 := by
  apply LinearEquiv.ext
  intro y
  apply Subtype.ext
  funext a
  change y.val (a * e u) = y.val a
  obtain ⟨t,ht⟩ := ap.normal a u
  have lc : IsLocallyConstant (fun s => y.val (e s * a)) := by
    have l := (c.smooth _ y.property).comp_continuous (ap.continuous.mul (continuous_const (y := a)))
    have h : IsLocallyConstant (fun s => y.val (1 * (e s * a))) := l.comp (fun f => f 1)
    simpa only [one_mul] using h
  obtain ⟨z,hz,δ,hδ,g,rfl⟩ := ap.strong.inter_open_nonempty _
    (lc.isOpen_fiber (y.val (e t * a))) ⟨t,rfl⟩
  change y.val (e (δ*i g) * a) = y.val (e t * a) at hz
  obtain ⟨g',hp⟩ := ap.normal_p a g
  rw [← ht,← hz,map_mul,mul_assoc,hp,c.left _ y.property _ (ap.rational δ hδ)]
  exact congrArg (fun v : W => v.val a) (DFunLike.congr_fun (fix g') y)

open Generation
variable [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

theorem ComplexConstituent.nonabelian (c : ComplexConstituent Γ W)
    (ad : Admissible (Shear.restrict (regular A ℂ) W c.stable))
    {Z : Type} [CommGroup Z] (ν : A →* Z) :
    ¬ ν.ker ≤ (Shear.restrict (regular A ℂ) W c.stable).ker := by
  intro kill
  let σ := Shear.restrict (regular A ℂ) W c.stable
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp (fun _ => c.infinite inferInstance)
  obtain ⟨x,nx⟩ := exists_ne (0 : W)
  have near : ∀ᶠ g in 𝓝 (1 : A), σ g x = x := by
    filter_upwards [(c.smooth _ x.property).eventually_eq 1] with g hg
    exact Subtype.ext (hg.trans (by simp))
  obtain ⟨U,cp,fix⟩ := compact_level near
  have top : cyclic σ x = ⊤ := restrict_simple c.stable c.simple _ (orbit_stable σ x)
    ((Submodule.ne_bot_iff _).mpr ⟨x,(generator σ x).property,nx⟩)
  have eq : fixedSpace σ U.toSubgroup = ⊤ := by
    apply top_unique
    rw [← top]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩ u hu
    have k : σ ((u*g)*(g*u)⁻¹) = 1 :=
      kill (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,map_mul,map_mul,mul_comm (ν u),mul_inv_cancel]))
    rw [map_mul,map_inv,mul_inv_eq_one] at k
    rw [← LinearEquiv.mul_apply,← map_mul,k,map_mul,LinearEquiv.mul_apply,show σ u x = x from fix hu]
  have : FiniteDimensional ℂ (fixedSpace σ U.toSubgroup) := ad U cp
  apply c.infinite
  apply Module.Finite.of_surjective (fixedSpace σ U.toSubgroup).subtype
  intro z
  exact ⟨⟨z,by rw [eq]; trivial⟩,rfl⟩

end
end ACSP.ClassSet
