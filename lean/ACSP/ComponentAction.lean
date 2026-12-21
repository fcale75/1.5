import ACSP.OpenComponent
import ACSP.DescentCharacter

/-!
# Rational translations on one component

An equality of characters after a rational translation is sufficient.
Approximate the translating element and the argument simultaneously
by rational points. Openness keeps the level and the translating
coset fixed, and local constancy keeps both character values fixed.
-/
namespace ACSP.Levels
open Kernel Filter Topology
variable {E A Γ k : Type} [Group E] [Group A] [Group Γ] [Field k]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace A] [IsTopologicalGroup A]
    {p : E →* A} {j : Γ →* E} {U : OpenSubgroup A}

omit [IsTopologicalGroup E] [IsTopologicalGroup A] in
theorem constant_near (ct : Continuous p) (f : V (pre p U) k) (x : pre p U) :
    ∀ᶠ y in 𝓝 x.val, ∃ h : y ∈ pre p U, f.val ⟨y,h⟩ = f.val x := by
  have op : IsOpen (pre p U : Set E) := U.isOpen.preimage ct
  have sub : IsOpen (Subtype.val '' {z : pre p U | f.val z = f.val x}) :=
    op.isOpenMap_subtype_val _ (f.property.2.isOpen_fiber _)
  filter_upwards [sub.eventually_mem ⟨x,rfl,rfl⟩] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z.property,hz⟩

def RationalAction (j : Γ →* E) (p : E →* A) (U : OpenSubgroup A)
    (a : A) (f f' : V (pre p U) k) : Prop :=
  ∀ γ : Γ, a⁻¹ * p (j γ) ∈ U → ∀ x y : (pre p U).comap j,
    y.val = γ⁻¹ * x.val * γ → f.val (atLevel j _ y) = f'.val (atLevel j _ x)

theorem RationalAction.on_completion (ct : Continuous p) (dense : DenseRange j)
    {a : A} {f f' : V (pre p U) k} (test : RationalAction j p U a f f')
    (g : E) (e : p g = a) (x y : pre p U) (conj : y.val = g⁻¹ * x.val * g) :
    f.val y = f'.val x := by
  have tr : Continuous (fun z : E × E => a⁻¹ * p z.1) :=
    continuous_const.mul (ct.comp continuous_fst)
  have c : Continuous (fun z : E × E => z.1⁻¹ * z.2 * z.1) :=
    (continuous_fst.inv.mul continuous_snd).mul continuous_fst
  have coset : ∀ᶠ z : E × E in 𝓝 (g,x.val), a⁻¹ * p z.1 ∈ U :=
    (tr.tendsto _).eventually (U.isOpen.eventually_mem (by simp [e]))
  have cx := (continuous_snd.tendsto (g,x.val)).eventually (constant_near ct f' x)
  have cy := (c.tendsto (g,x.val)).eventually (conj ▸ constant_near ct f y :
    ∀ᶠ w in 𝓝 (g⁻¹ * x.val * g), ∃ hw : w ∈ pre p U, f.val ⟨w,hw⟩ = f.val y)
  obtain ⟨_,⟨hγ,⟨hx,ex⟩,⟨hy,ey⟩⟩,⟨γ,z⟩,rfl⟩ := mem_closure_iff_nhds.mp
    (dense.prodMap dense (g,x.val)) _ (coset.and (cx.and cy))
  change j z ∈ pre p U at hx
  change (j γ)⁻¹ * j z * j γ ∈ pre p U at hy
  have hz : j (γ⁻¹ * z * γ) ∈ pre p U := by rwa [map_mul,map_mul,map_inv]
  have eq := test γ hγ ⟨z,hx⟩ ⟨_,hz⟩ rfl
  have yEq : atLevel j (pre p U) ⟨_,hz⟩ = ⟨_,hy⟩ :=
    Subtype.ext (by change j (γ⁻¹ * z * γ) = _; rw [map_mul,map_mul,map_inv])
  rw [yEq] at eq
  exact ey.symm.trans (eq.trans ex)

end ACSP.Levels
