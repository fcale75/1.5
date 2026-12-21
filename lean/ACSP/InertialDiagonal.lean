import ACSP.Similitudes

/-! # The centralizer of a regular inertial parameter

The characters on the normal subgroup are restrictions of characters
of the whole group. Thus every element preserves the individual
character spaces. Distinctness makes each of these a line. -/
namespace ACSP.Picard.Sim
open Matrix
open scoped Matrix
noncomputable section
variable {k I G : Type} [Field k] [Group G]

theorem diagonal_injective : Function.Injective (diag (I := I) (F := k)) := by
  intro x y h
  refine Prod.ext (congrArg (fun a : GroupAt k I => a.1) h) (funext fun i => funext fun j => Units.ext ?_)
  have e : (diagGL (x.2 i)).val j j = (diagGL (y.2 i)).val j j :=
    congrArg (fun z => (z.2 i).val j j) h
  rwa [diagGL_val,diagGL_val,diagonal_apply_eq,diagonal_apply_eq] at e

theorem diagonal_of_commutes (A : GL (Fin 3) k) (d : Fin 3 → kˣ)
    (sep : Function.Injective d) (e : A * diagGL d = diagGL d * A) :
    ∃ b : Fin 3 → kˣ, diagGL b = A := by
  have z (i j : Fin 3) (ne : i ≠ j) : A.val i j = 0 := by
    have eq := congrArg (fun g : GL (Fin 3) k => g.val i j) e
    rw [Units.val_mul,Units.val_mul,diagGL_val,mul_diagonal,diagonal_mul,
      mul_comm (d i).val] at eq
    exact by_contra fun h => ne (sep (Units.ext (mul_left_cancel₀ h eq.symm)))
  have tri : A.val.IsUpperTriangular := fun i j lt => z i j (ne_of_gt lt)
  have nz := ((isUnit_iff_isUnit_det A.val).mp A.isUnit).ne_zero
  rw [det_of_isUpperTriangular tri,Finset.prod_ne_zero_iff] at nz
  refine ⟨fun i => Units.mk0 _ (nz i (Finset.mem_univ i)),Units.ext ?_⟩
  ext i j
  rw [diagGL_val]
  by_cases e : i = j
  · subst j
    rw [diagonal_apply_eq]
    rfl
  rw [diagonal_apply_ne _ e,z i j e]

theorem toral_of_inertia (N : Subgroup G) [n : N.Normal]
    (φ : G →* GroupAt k I) (r : G →* Torus k I)
    (matchN : ∀ w ∈ N, φ w = diag (r w))
    (sep : ∀ i, ∃ w ∈ N, Function.Injective ((r w).2 i)) :
    ∃ ψ : G →* Torus k I, ∀ g, diag (ψ g) = φ g := by
  have comm (g w : G) (hw : w ∈ N) : φ g * diag (r w) = diag (r w) * φ g := by
    have e := matchN _ (n.conj_mem w hw g)
    rw [map_mul,map_mul,map_inv,matchN w hw,map_mul r,map_mul r,map_inv r,
      mul_comm (r g),mul_assoc (r w),mul_inv_cancel,mul_one] at e
    exact (eq_mul_inv_iff_mul_eq.mp e.symm).symm
  have d (g : G) (i : I) : ∃ b : Fin 3 → kˣ, diagGL b = (φ g).2 i := by
    obtain ⟨w,hw,h⟩ := sep i
    exact diagonal_of_commutes _ _ h (congrArg (fun z => z.2 i) (comm g w hw))
  choose b hb using d
  let p : G → Torus k I := fun g => ((φ g).1,b g)
  have hp (g : G) : diag (p g) = φ g := Prod.ext rfl (funext (hb g))
  refine ⟨⟨⟨p,?_⟩,?_⟩,hp⟩
  · apply diagonal_injective
    rw [hp,map_one,map_one]
  · intro g h
    apply diagonal_injective
    rw [hp,map_mul,map_mul,hp,hp]

end
end ACSP.Picard.Sim
