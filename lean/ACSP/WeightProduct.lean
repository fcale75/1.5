import ACSP.WeightTriangular

/-! # The opposite flags recover the multiplication -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

namespace Grading
variable (D : Grading τ I V)


variable [Fintype I] {g : G} (h : D.Good g)

theorem preserves_lower {n : ℤ} {x : V} (a : x ∈ D.fil n) :
    D.changeBasis h x ∈ D.fil n := by
  have eq := (D.fil n).add_mem (D.mono (by omega : n-1 ≤ n) (D.drops h a)) a
  rwa [sub_add_cancel] at eq

theorem product_error {m n : ℤ} {x y : V} (hx : x ∈ D.fil m) (hy : y ∈ D.fil n) :
    D.mul (D.changeBasis h x) (D.changeBasis h y) - D.mul x y ∈ D.fil (m+n-1) := by
  have a := D.mul_mem (D.drops h hx) (D.preserves_lower h hy)
  have b := D.mul_mem hx (D.drops h hy)
  rw [show m-1+n = m+n-1 by omega,map_sub D.mul,LinearMap.sub_apply] at a
  rw [show m+(n-1) = m+n-1 by omega,map_sub] at b
  simpa only [sub_add_sub_cancel] using (D.fil _).add_mem a b

theorem product_basis (i j : I) :
    D.changeBasis h (D.mul (D.b i) (D.b j)) =
      D.mul (D.changeBasis h (D.b i)) (D.changeBasis h (D.b j)) := by
  have high : D.mul (D.b i) (D.b j) ∈ D.opposite.fil (-(D.w i + D.w j)) := by
    rw [neg_add]
    exact D.opposite.basis_mul i j
  rw [D.change_pure h _ (D.basis_mul i j) high]
  apply D.unique h _ high (D.product_error h (D.basis_mem i) (D.basis_mem j))
  rw [D.preserve,neg_add]
  exact D.opposite.mul_mem (D.opposite_raises h i) (D.opposite_raises h j)

theorem product (x y : V) :
    D.triangular h (D.mul x y) = D.mul (D.triangular h x) (D.triangular h y) := by
  let f := D.changeBasis h
  change f (D.mul x y) = D.mul (f x) (f y)
  suffices eq : f.comp (D.mul x) = (D.mul (f x)).comp f from LinearMap.congr_fun eq y
  apply D.b.ext
  intro j
  have e : f.comp (D.mul.flip (D.b j)) = (D.mul.flip (f (D.b j))).comp f :=
    D.b.ext (fun i => D.product_basis h i j)
  exact LinearMap.congr_fun e x

theorem factors (good : D.Good g) :
    ∃ a ∈ generated τ, (∀ n x, x ∈ D.fil n → D.act a x ∈ D.fil n) ∧
      ∀ n x, x ∈ D.opposite.fil n → D.act (g*a) x ∈ D.opposite.fil n := by
  obtain ⟨a,ha⟩ := D.full (D.triangular good) (D.product good)
  refine ⟨a,reverse_le τ (D.opposite.raises_mem ?_),?_,?_⟩
  · intro i j le
    change -D.w i ≤ -D.w j at le
    change D.coord i (D.act a (D.b j) - D.b j) = 0
    rw [ha]
    exact D.drops good (D.basis_mem j) i (by omega)
  · intro n x hx
    rw [ha]
    exact D.preserves_lower good hx
  · intro n x hx
    rw [map_mul,LinearEquiv.mul_apply,ha]
    exact D.opposite.sends ((D.act g).toLinearMap.comp (D.changeBasis good)) _
      (fun i hi => D.opposite.mono hi (D.opposite_raises good i)) hx

end Grading
end WeightGroups
end
end ACSP.Detection
