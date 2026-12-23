import ACSP.HurwitzThreeAxes

/-!
# The obstruction at three without classification of extensions

The product of the three signs forces the coefficient of the
generating cocycle to vanish. The remaining defect is principal,
so a linear correction embeds the dual simple module upstairs.
This contradicts its exclusion by the twisted simple rank.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

variable [CharP k 2] (L : Line ρ σ)
    (f : Dual k V →ₗ[k] P) (hf : Intertwines τ σ f)
    (w : Fin 3 → G) (l : Fin 3 → Dual k V)
    (stable : ∀ i, pull τ (w i) (l i) = l i)
    (x : P) (axis : ∀ i, σ (w i) x - x = f (l i))
    (bar : ρ ((w 0)^2 * (w 1)^2 * (w 2)^2) = 1)
    (e : G → V) (value : ∀ i, l i (e (w i)) = 1)

include L hf stable axis bar value in
theorem three_obstruction [FiniteDimensional k V] (gen : Generates τ e)
    (ne : f ≠ 0) (no : Excluded τ ρ) : False := by
  obtain ⟨m,hm⟩ := L.onto x
  obtain ⟨s,hs⟩ := L.q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr L.onto)
  let u := s.comp f
  have hu : L.q.comp u = f := by unfold u; rw [← LinearMap.comp_assoc,hs,LinearMap.id_comp]
  obtain ⟨d,hd,h⟩ := defect τ ρ σ L.r L.inj L.fixed L.q L.ker L.act u (by rw [hu]; exact hf)
  obtain ⟨a,v,hv⟩ := gen.2.1 d hd
  have zero := coefficient_zero τ ρ σ L f w l stable x axis bar e value m hm u hu d h a v hv
  let b := u - L.r.comp (Dual.eval k V v)
  have comm : Intertwines τ ρ b := by
    intro g z
    change ρ g (u (pull τ g z) - L.r (pull τ g z v)) = u z - L.r (z v)
    rw [map_sub,L.fixed,pull_apply]
    have ed := h g z
    rw [hv,zero,zero_smul,zero_add,diff,map_sub,map_sub] at ed
    exact sub_eq_zero.mp (by rw [sub_sub_sub_comm,ed,sub_self])
  apply ne
  have eq : L.q.comp b = f := by
    apply LinearMap.ext
    intro z
    have zr : L.q (L.r (z v)) = 0 := by
      rw [← LinearMap.mem_ker,L.ker]
      exact ⟨_,rfl⟩
    change L.q (u z - L.r (z v)) = f z
    rw [map_sub,zr,sub_zero]
    exact LinearMap.congr_fun hu z
  rw [← eq,no b comm,LinearMap.comp_zero]

structure Axes (w : Fin 3 → G) where
  map : Dual k V →ₗ[k] P
  ne : map ≠ 0
  equiv : Intertwines τ σ map
  l : Fin 3 → Dual k V
  stable : ∀ i, pull τ (w i) (l i) = l i
  x : P
  axis : ∀ i, σ (w i) x - x = map (l i)
  e : G → V
  value : ∀ i, l i (e (w i)) = 1
  gen : Generates τ e

variable (α : G →* Y ≃ₗ[k] Y)
include bar L in
theorem not_surjective [FiniteDimensional k V] (D : Axes τ α w)
    (no : Excluded τ ρ) (p : P →ₗ[k] Y) (act : ∀ g v, p (σ g v) = α g (p v))
    (inj : Function.Injective p) : ¬Function.Surjective p := by
  intro sur
  let R : Line ρ α := {
    r := L.r
    inj := L.inj
    fixed := L.fixed
    q := p.comp L.q
    ker := by rw [LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr inj,Submodule.comap_bot,L.ker]
    act := by intro g v; rw [LinearMap.comp_apply,L.act,act,LinearMap.comp_apply]
    onto := sur.comp L.onto }
  exact three_obstruction τ ρ α R D.map D.equiv w D.l D.stable D.x D.axis bar
    D.e D.value D.gen D.ne no

end
end ACSP.Hurwitz.FixedLine
