import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The translate of a single lattice-fixed vector

For an action with a scalar multiplication law, translates of a
lattice-fixed vector are simultaneous eigenvectors. If the eigenvalues
distinguish cosets, choose one translate per character. This gives a
basis whenever the translates span. A vector fixed by the lattice in a
second action with the same law then defines a unique intertwiner.
-/
namespace ACSP.Theta
open Module
noncomputable section
variable {M k Y Z : Type} [AddCommGroup M] [Field k] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] {W : M → Y ≃ₗ[k] Y} {u : M → Z ≃ₗ[k] Z}
    {a : M → M → kˣ} {L : Set M} {φ : Y} {z : Z}

structure Law (a : M → M → kˣ) (W : M → Y ≃ₗ[k] Y) : Prop where
  zero : ∀ f, W 0 f = f
  mul : ∀ m n f, W m (W n f) = (a m n : k) • W (m+n) f

def Fixed (L : Set M) (W : M → Y ≃ₗ[k] Y) (φ : Y) := ∀ l ∈ L, W l φ = φ

def Cyclic (W : M → Y ≃ₗ[k] Y) (φ : Y) :=
  Submodule.span k (Set.range fun m => W m φ) = ⊤

def weight (a : M → M → kˣ) (L : Set M) (m : M) (l : L) : k :=
  (a l m : k) / (a m l : k)

def Separates (a : M → M → kˣ) (L : Set M) :=
  ∀ m n, weight a L m = weight a L n → m - n ∈ L

def Intertwines (W : M → Y ≃ₗ[k] Y) (u : M → Z ≃ₗ[k] Z) (T : Y →ₗ[k] Z) :=
  ∀ m f, T (W m f) = u m (T f)

theorem eigen (w : Law a W) (h : Fixed L W φ) (m : M) (l : L) :
    W l (W m φ) = weight a L m l • W m φ := by
  have e := w.mul m l φ
  rw [h _ l.property] at e
  rw [w.mul,add_comm l.val m,weight]
  conv_rhs => rhs; rw [e]
  rw [smul_smul,div_mul_cancel₀ _ (a m l).ne_zero]

theorem proportional (w : Law a W) (h : Fixed L W φ) {m n : M} (d : m - n ∈ L) :
    W n φ = (a n (m-n) : k) • W m φ := by
  simpa only [h _ d,add_sub_cancel] using w.mul n (m-n) φ

theorem independent (w : Law a W) (h : Fixed L W φ) (nz : φ ≠ 0)
    {ι : Type} (r : ι → M) (inj : Function.Injective (fun i => weight a L (r i))) :
    LinearIndependent k (fun i => W (r i) φ) := by
  let f : L → Module.End k Y := fun l => (W l).toLinearMap
  have comm (l t : L) : Commute (f l) (f t) := by
    have eq : (a l t : k) = (a t l : k) := by
      apply (smul_left_inj ((W (l.val+t.val)).map_ne_zero_iff.mpr nz)).mp
      rw [← w.mul,add_comm l.val t.val,← w.mul,h _ l.property,h _ t.property,
        h _ l.property]
    apply LinearMap.ext
    intro y
    change W l (W t y) = W t (W l y)
    rw [w.mul,w.mul,eq,add_comm l.val t.val]
  have ind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun l t => Module.End.mapsTo_maxGenEigenspace_of_comm (comm t l))
  refine (ind.comp inj).linearIndependent _ ?_ (fun i => (W (r i)).map_ne_zero_iff.mpr nz)
  intro i
  apply (Submodule.mem_iInf _).mpr
  intro l
  apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
  refine ⟨1,?_⟩
  rw [pow_one,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero]
  exact eigen w h (r i) l

omit [AddCommGroup M] in
theorem unique (cy : Cyclic W φ) {T T' : Y →ₗ[k] Z} (h : Intertwines W u T)
    (h' : Intertwines W u T') (eq : T φ = T' φ) : T = T' := by
  exact LinearMap.ext_on_range cy fun m => by rw [h,h',eq]

theorem extend (w : Law a W) (b : Law a u) (sep : Separates a L)
    (h : Fixed L W φ) (nz : φ ≠ 0) (cy : Cyclic W φ) (hz : Fixed L u z) :
    ∃! T : Y →ₗ[k] Z, T φ = z ∧ Intertwines W u T := by
  let Ξ := Set.range (weight a L)
  let r : Ξ → M := fun i => i.property.choose
  have rep (i : Ξ) : weight a L (r i) = i.val := i.property.choose_spec
  have inj : Function.Injective (fun i => weight a L (r i)) := by
    intro i j e
    exact Subtype.ext ((rep i).symm.trans (e.trans (rep j)))
  have diff (n : M) : r (Set.rangeFactorization (weight a L) n) - n ∈ L :=
    sep _ _ (rep _)
  have sp : ⊤ ≤ Submodule.span k (Set.range fun i => W (r i) φ) := by
    rw [← show Submodule.span k (Set.range fun m => W m φ) = ⊤ from cy]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [proportional w h (diff n)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  let B := Basis.mk (independent w h nz r inj) sp
  let T := B.constr k (fun i => u (r i) z)
  have onRep (i : Ξ) : T (W (r i) φ) = u (r i) z := by
    simpa only [B,Basis.mk_apply] using B.constr_basis k (fun i => u (r i) z) i
  have onAll (n : M) : T (W n φ) = u n z := by
    rw [proportional w h (diff n),map_smul,onRep,← proportional b hz (diff n)]
  have atφ : T φ = z := by simpa only [w.zero,b.zero] using onAll 0
  have int : Intertwines W u T := by
    intro m
    have e : T.comp (W m).toLinearMap = (u m).toLinearMap.comp T := by
      apply LinearMap.ext_on_range cy
      intro n
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,w.mul,map_smul,onAll,b.mul]
    exact LinearMap.congr_fun e
  exact ⟨T,⟨atφ,int⟩,fun _ h' => unique cy h'.2 int (h'.1.trans atφ.symm)⟩

end
end ACSP.Theta
