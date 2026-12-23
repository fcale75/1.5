import ACSP.DihedralIntegralAxis

/-! # Extract the rank-one subgroup from the integral adelic action

The first component records all primes away from p. At p the split
order gives two by two blocks. Act only on the chosen coordinate.
-/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "vec" => (Fin 2 → ZMod p)
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))
open Levels
variable {I : Type} [DecidableEq I] {M G : Type} [AddCommGroup M] [Group G]
    {e : (I → Fin 2 → ZMod p) ≃+ M} {i : I} {π : G →* Equiv.Perm M}
variable [Fintype I] {X : Type} [Monoid X]
local notation "Blocks" => Matrix I I (Matrix (Fin 2) (Fin 2) ℤ_[p])

def block (i : I) (g : Group₂ ℤ_[p]) : Blocks :=
  Matrix.diagonal (fun j => if j = i then g.val else 1)

theorem block_mul (i : I) (g h : Group₂ ℤ_[p]) :
    block i (g*h) = block i g * block i h := by
  rw [block,block,block,Matrix.diagonal_mul_diagonal,SpecialLinearGroup.coe_mul]
  congr 1
  funext j
  by_cases e : j = i <;> simp [e]

theorem block_square (i : I) {β : Mat} (g h : Group₂ ℤ_[p]) (eq : β * g.val = h.val * β) :
    block i h * Matrix.scalar I β = Matrix.scalar I β * block i g := by
  rw [block,block,Matrix.scalar_apply,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases e : j = i <;> simp [e,eq]

def residueAction (m : Blocks) (w : I → vec) (j : I) : vec :=
  ∑ l, (red) (m j l) *ᵥ w l

theorem residue_block (i : I) (g : Group₂ ℤ_[p]) (w : I → vec) (j : I) :
    residueAction (block i g) w j = if j = i then (red) g.val *ᵥ w j else w j := by
  rw [residueAction,Finset.sum_eq_single j]
  · rw [block,Matrix.diagonal_apply_eq]
    split <;> simp
  · intro l _ h
    rw [block,Matrix.diagonal_apply_ne _ h.symm,map_zero,zero_mulVec]
  simp

structure LocalBlocks (f : G →* X × Blocks) (π : G →* Equiv.Perm M)
    (e : (I → vec) ≃+ M) (i : I) : Prop where
  faithful : Function.Injective f
  contains : ∀ g : Group₂ ℤ_[p], ((1 : X),block i g) ∈ Set.range f
  reduction : ∀ g (w : I → vec), e.symm (π g (e w)) = residueAction (f g).2 w

namespace LocalBlocks
variable {f : G →* X × Matrix I I (Matrix (Fin 2) (Fin 2) ℤ_[p])}
variable (L : LocalBlocks f π e i)

def subgroup : Group₂ ℤ_[p] →* G :=
  MonoidHom.mk' (fun g => (L.contains g).choose) (by
    intro g h
    apply L.faithful
    rw [map_mul,(L.contains _).choose_spec,(L.contains _).choose_spec,
      (L.contains _).choose_spec,Prod.mk_mul_mk,one_mul,block_mul])

theorem coordinates (g : Group₂ ℤ_[p]) : f (L.subgroup g) = (1,block i g) :=
  (L.contains g).choose_spec

def axis : Axis π e i where
  embed := L.subgroup
  action g w j := by
    rw [L.reduction,L.coordinates]
    exact residue_block _ _ _ _

theorem compatible {β : Matrix (Fin 2) (Fin 2) ℤ_[p]}
    {a : X × Matrix I I (Matrix (Fin 2) (Fin 2) ℤ_[p])} (diag : a.2 = Matrix.scalar I β)
    (g h : Group₂ ℤ_[p]) (eq : β * g.val = h.val * β) :
    f (L.axis.embed h) * a = a * f (L.axis.embed g) := by
  change f (L.subgroup h) * a = a * f (L.subgroup g)
  rw [L.coordinates,L.coordinates]
  apply Prod.ext
  · simp
  simp only [Prod.snd_mul,diag,block_square i g h eq]

end LocalBlocks
end
end ACSP.Arithmetic.Dihedral.RankOne
