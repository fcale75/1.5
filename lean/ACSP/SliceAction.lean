import ACSP.Intertwining
import ACSP.UniformPeriod

/-!
# The three-variable rank bound determines the action on a slice

A linear functional with the prescribed character on the i-th row
already transforms by the full rank-one character. Apply this to
evaluation of any Heisenberg intertwiner into a Schrödinger model on
the slice. On that slice the i-th coordinate is nonzero.
-/
namespace ACSP.Sp
open Matrix Shear Frequency Slices Intertwining Cover
open scoped Matrix

variable {G P k V : Type*} [Group G] [Field P] [Field k] [AddCommGroup V] [Module k V]

def transforms (μ : G →* V ≃ₗ[k] V) (χ : G →* kˣ) (l : V →ₗ[k] k) : Subgroup G where
  carrier := {g | ∀ x, l (μ g x) = (χ g : k) * l x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [map_mul,LinearEquiv.mul_apply,hg,hh,map_mul,Units.val_mul,mul_assoc]
  inv_mem' := by
    intro g hg x
    have h := hg (μ g⁻¹ x)
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
    change l x = _ at h
    rw [map_inv χ,h,← mul_assoc,Units.inv_mul,one_mul]

variable [NeZero (2 : P)] [IsAlgClosed k] {ψ : P → kˣ}
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)

theorem row_functional (nt : ∃ y, ψ y ≠ 1)
    (per : LocalPeriods (ρ.comp (N (Fin 3) P).subtype))
    (low : Low (ρ.comp (N (Fin 3) P).subtype) (pairing add))
    {c : P} (nc : c ≠ 0) {u : Col P} {i : Fin 3} (ni : u i ≠ 0)
    (l : V →ₗ[k] k)
    (roweq : ∀ j a x, l (ρ (upper (Shear.row i j a) (row_symmetric _ _ _)) x) =
      (ψ (trace (point c u * Shear.row i j a)) : k) * l x)
    (B : Mat P) (sym : B.IsSymm) (x : V) :
    l (ρ (upper B sym) x) = (ψ (trace (point c u * B)) : k) * l x := by
  let μ := ρ.comp (N (Fin 3) P).subtype
  let M := point c u
  let χ := traceChar add M
  let H := transforms μ χ l
  have sm : M.IsSymm := by
    ext a b
    simp only [M,point,transpose_apply,of_apply]
    ring
  have r : M.rank ≤ 1 := by
    have e : M = vecMulVec (c • u) u := by ext a b; rfl
    rw [e]
    exact rank_vecMulVec_le _ _
  have diag : M i i ≠ 0 := mul_ne_zero (mul_ne_zero nc ni) ni
  have rows (j) (a : P) : ∃ h : H, H.subtype h = (pairing add).shear (Shear.row i j a) := by
    exact ⟨⟨n _ (row_symmetric i j a),roweq j a⟩,(shear_eq add _ (row_symmetric i j a)).symm⟩
  have le : relations μ χ ≤ l.ker := by
    change relations μ ((pairing add).char M) ≤ l.ker
    rw [← partial_eq_full μ (pairing add) (fun a b => (commute a b).map μ) per add nt low
      sm r i diag H.subtype rows]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,v⟩,rfl⟩
    change l (μ h.val v - (χ h.val : k) • v) = 0
    rw [map_sub,map_smul,smul_eq_mul,h.property,sub_self]
  have z : l (ρ (upper B sym) x - (ψ (trace (M * B)) : k) • x) = 0 :=
    le (Submodule.subset_span ⟨(n B sym,x),rfl⟩)
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z

abbrev Slice (i : Fin 3) (d : P) := {u : Col P // u i = d}

variable {E L Y Q : Type*} [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [IsTopologicalGroup E] [AddCommGroup Y] [Module k Y]
    {p : E →* L} {σ : E} {i : Fin 3} {c d : P}

/-- The hypotheses about the two-variable model concern its ordinary
Heisenberg operators, the covariance relation, and the values of
lifted upper shear operators. There is no decomposition hypothesis on V. -/
theorem slice_action (nt : ∃ y, ψ y ≠ 1)
    (per : LocalPeriods (ρ.comp (N (Fin 3) P).subtype))
    (low : Low (ρ.comp (N (Fin 3) P).subtype) (pairing add))
    (nc : c ≠ 0) (nd : d ≠ 0)
    (cover : Cover.Minimal p σ) (ι : L →* GroupSp (Fin 3) P) (ω : E →* Y ≃ₗ[k] Y)
    (sa : ∀ x, IsLocallyConstant (fun g => ρ (ι (p g)) x))
    (sb : ∀ y, IsLocallyConstant (fun g => ω g y))
    (a : Q → GroupSp (Fin 3) P) (b : Q → Y ≃ₗ[k] Y)
    (cov : ∀ g q, ∃ r, ι (p g) * a q = a r * ι (p g) ∧ ω g * b q = b r * ω g)
    (val : Y →ₗ[k] Slice i d → k) (inj : Function.Injective val)
    (rows : ∀ j t, ∃ q, a q = upper (Shear.row i j t) (row_symmetric _ _ _) ∧
      ∀ y u, val (b q y) u = (ψ (trace (point c u.val * Shear.row i j t)) : k) * val y u)
    (S : Set E) (gen : Subgroup.normalClosure (p '' S) = ⊤)
    (upper_lifts : ∀ g ∈ S, ∃ B : Mat P, ∃ h : B.IsSymm, ι (p g) = upper B h ∧
      ∀ y u, val (ω g y) u = (ψ (trace (point c u.val * B)) : k) * val y u)
    (g : E) (f : V →ₗ[k] Y) (hf : Respects (fun q => ρ (a q)) b f) (x : V) :
    f (ρ (ι (p g)) x) = ω g (f x) := by
  let α := (ρ.comp ι).comp p
  have conj : Covariant α ω (fun q => ρ (a q)) b := by
    intro e q
    obtain ⟨r,ea,eb⟩ := cov e q
    refine ⟨r,?_,eb⟩
    change ρ (ι (p e)) * ρ (a q) = ρ (a r) * ρ (ι (p e))
    rw [← map_mul,ea,map_mul]
  refine Intertwining.all α ω _ _ cover sa sb conj S gen ?_ g f hf x
  intro e he F hF v
  obtain ⟨B,sym,act,formula⟩ := upper_lifts e he
  change F (ρ (ι (p e)) v) = _
  rw [act]
  apply inj
  funext u
  rw [formula]
  let l : V →ₗ[k] k := (LinearMap.proj u).comp (val.comp F)
  have ne : u.val i ≠ 0 := fun z => nd (u.property.symm.trans z)
  apply row_functional add ρ nt per low nc ne l _ B sym v
  intro j t y
  obtain ⟨q,hq,phase⟩ := rows j t
  change val (F (ρ (upper _ _) y)) u = _ * val (F y) u
  rw [← hq,hF q y,phase]

end ACSP.Sp

