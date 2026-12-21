import ACSP.CurvePolynomialProducts

/-! # Translation lifts are unique up to scalar

An invertible operator preserving the zero set of every section
takes the constant 1 to another constant. Subtracting constants
then determines its effect on every section at every affine point.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {n m : ℕ}

theorem determined {z w : Space k n} (s : Finset k)
    (h : ∀ x ∉ s, ∀ y, (E k).toAffine.Nonsingular x y → read z x y = read w x y) :
    z = w := by
  by_contra ne
  have nz := nonzero (sub_ne_zero.mpr ne)
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (s ∪ (poly (z-w)).roots.toFinset)
  rw [Finset.mem_union,not_or,Multiset.mem_toFinset,mem_roots nz] at hx
  obtain ⟨y,hy⟩ := all_x x
  apply hx.2
  apply (root_iff (z-w) hy).mpr
  left
  change read (z-w) x y = 0
  rw [read_sub,h _ hx.1 y hy,sub_self]

theorem affine_unit {z : Space k n}
    (h : ∀ x y, (E k).toAffine.Nonsingular x y → read z x y ≠ 0) :
    ∃ c : kˣ, z = c.val • one k n := by
  have d : (poly z).natDegree = 0 := by
    by_contra nz
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (poly z)
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero nz)))
    obtain ⟨y,hy⟩ := all_x x
    rcases (root_iff z hy).mp hx with e|e
    · exact h x y hy e
    rw [Affine.Point.neg_some] at e
    exact h x _ ((Affine.nonsingular_neg ..).mpr hy) e
  have b : z.2.val = 0 := by
    by_contra hb
    have u := norm_degree (A := z.1.val) hb
    unfold poly at d
    omega
  have a : z.1.val.natDegree = 0 := by
    simp only [poly,normPoly,b,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,natDegree_pow] at d
    omega
  let c := z.1.val.coeff 0
  have val (x y) : read z x y = c := by
    unfold read
    rw [eq_C_of_natDegree_eq_zero a,b,eval_C,eval_zero,mul_zero,add_zero]
  obtain ⟨y,hy⟩ := all_x (0:k)
  have hc : c ≠ 0 := (val 0 y) ▸ h 0 y hy
  refine ⟨Units.mk0 c hc,determined ∅ (fun x _ u _ => ?_)⟩
  rw [val,read_scale,read_one,mul_one]
  rfl

theorem rigid (f : Space k n ≃ₗ[k] Space k n)
    (same : ∀ z P, vanishes (f z) P ↔ vanishes z P) :
    ∃ c : kˣ, ∀ z, f z = c.val • z := by
  obtain ⟨c,hc⟩ := affine_unit (z := f (one k n)) (by
    intro x y h e
    have zero : read (one k n) x y = 0 := (same _ (.some x y h)).mp e
    exact one_ne_zero ((read_one _ _).symm.trans zero))
  refine ⟨c,fun z => determined ∅ ?_⟩
  intro x _ y h
  let a := read z x y
  have e : read (z - a • one k n) x y = 0 := by rw [read_sub,read_scale,read_one,mul_one,sub_self]
  have t : read (f (z - a • one k n)) x y = 0 := (same _ (.some x y h)).mpr e
  rw [map_sub,map_smul,hc,read_sub,read_scale,read_scale,read_one,mul_one,sub_eq_zero] at t
  rw [t,read_scale,mul_comm]

def Moves (u : Points k) (f : Space k n ≃ₗ[k] Space k n) : Prop :=
  ∀ z P, vanishes (f z) P ↔ vanishes z (P+u)

theorem translation_product {x y : Points k}
    {f g h : Space k n ≃ₗ[k] Space k n} (a : Moves x f) (b : Moves y g)
    (d : Moves (x+y) h) : ∃ c : kˣ, ∀ z, f (g z) = c.val • h z := by
  obtain ⟨c,hc⟩ := rigid (h.symm.trans (g.trans f)) (by
    intro z P
    change vanishes (f (g (h.symm z))) P ↔ _
    rw [a,b,add_assoc,← d,h.apply_symm_apply])
  refine ⟨c,fun z => ?_⟩
  simpa using hc (h z)

def translations (n : ℕ) (f : Points k → Space k n ≃ₗ[k] Space k n)
    (h : ∀ u, n • u = 0 → Moves u (f u)) : Translations k (Space k n) n where
  nonzero := ⟨⟨_,_,one_ne k n⟩⟩
  op := f
  product x y hx hy := translation_product (h x hx) (h y hy) (h (x+y) (by rw [smul_add,hx,hy,add_zero]))

end
end ACSP.Inversion.HamiltonCurve.Pole
