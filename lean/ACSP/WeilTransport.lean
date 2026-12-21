import ACSP.WeilIndependence
import ACSP.CanonicalTwo

/-!
# Existence of individual operators in every coefficient characteristic

Cyclicity of every nonzero vector makes the intertwiner constructed
from the orbit sum an isomorphism. No multiplicative choice is needed.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

theorem Datum.transport (D : Datum O lc φ) (i : I) (g : GroupSp I P) :
    ∃ T : Test k I P ≃ₗ[k] Test k I P, ∀ m t, T * S lc m t = S lc (act g m) t * T := by
  obtain ⟨y,hy,ny⟩ := D.fixed_nonzero i g
  obtain ⟨T,⟨e,int⟩,_⟩ := D.sd.intertwiner lc D.half D.ball D.nt (translated_law lc g) hy
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    by_contra nx
    have zero : T = 0 := by
      apply LinearMap.ext_on_range (cyclic lc D.nt nx)
      intro m
      rw [int,hx,map_zero,LinearMap.zero_apply]
    exact ny (e.symm.trans (by rw [zero,LinearMap.zero_apply]))
  have sur : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← show Submodule.span k (Set.range fun m => op lc m y) = ⊤ from cyclic lc D.nt ny]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    refine ⟨op lc (act g⁻¹ m) φ,?_⟩
    rw [int,e,translated,← act_mul,mul_inv_cancel,act_one]
  refine ⟨LinearEquiv.ofBijective T ⟨inj,sur⟩,fun m t => ?_⟩
  apply LinearEquiv.ext
  intro f
  change T (S lc m t f) = S lc (act g m) t (T f)
  rw [center_factor m t,center_factor (act g m) t,map_smul,int]

variable {ψ₀ : P → kˣ} [ProperSpace P]

theorem Base.transport (D : Base O ψ₀) (h : IsLocallyConstant ψ₀) (c : Pˣ)
    (g : GroupSp (Fin 2) P) :
    ∃ T : Jacobi.S k P ≃ₗ[k] Jacobi.S k P, ∀ v t,
      T * Jacobi.schrodinger h c.val v t = Jacobi.schrodinger h c.val (act g v) t * T := by
  obtain ⟨T,ht⟩ := (D.datum (Fin 2)).transport 0 (change (twice c) g)
  have rel (a : P) : D.char (2*c.val) (.ofAdd a) = D.char 1 (.ofAdd ((twice c).val * a)) := by
    change ψ₀ _ = ψ₀ (1 * (2*c.val*a))
    rw [one_mul,toAdd_ofAdd]
  refine ⟨T,fun v t => ?_⟩
  rw [D.compare h c,D.compare h c,scale_operator (D.lc 1) _ (twice c) rel,
    scale_operator (D.lc 1) _ (twice c) rel,ht,change_act]

end
end ACSP.Sp.Parameter
