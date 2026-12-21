import ACSP.WeilSmooth

/-!
# A finite orbit associated to each symplectic matrix

For a lattice L fixed by the integral ball, the operators indexed
by gL multiply without a scalar. Their orbit of the ball is finite.
Reflection preserves this orbit and fixes only the ball, since two
is invertible in the ring of integers.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

omit [CharZero P] [Fintype I] [DecidableEq I] in
theorem Ball.compact (ball : Ball O φ) (i : I) : IsCompact (O : Set P) := by
  have eq : (O : Set P) = (fun x : I → P => x i) '' Function.support φ.val := by
    ext z
    constructor
    · intro hz
      refine ⟨fun _ => z,?_,rfl⟩
      exact Function.mem_support.mpr (by rw [ball.1 _ (fun _ => hz)]; exact one_ne_zero)
    rintro ⟨x,hx,rfl⟩
    by_contra h
    exact hx (ball.2 x (fun e => h (e i)))
  rw [eq]
  exact φ.property.2.image (continuous_apply i)

abbrev translated (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))) (g : GroupSp I P)
    (m : Vec I P) := op lc (act g m)

theorem translated_law (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))) (g : GroupSp I P) :
    Theta.Law (phase ψ) (translated lc g) := by
  constructor
  · intro f
    unfold translated
    rw [show act g 0 = 0 from mulVec_zero _,(law lc).zero]
  intro m n f
  unfold translated
  rw [(law lc).mul,phase,preserved,phase,show act g (m+n) = act g m + act g n from mulVec_add _ _ _]

theorem Ball.trivial (ball : Ball O φ) (sd : SelfDual O ψ) (half : (2:P)⁻¹ ∈ O)
    (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    {m n : Vec I P} (hm : m ∈ lattice O) (hn : n ∈ lattice O) : phase ψ m n = 1 := by
  have f := sd.fixed lc half ball
  have sum : m+n ∈ lattice O := fun i => O.add_mem (hm i) (hn i)
  have e := (law lc).mul m n φ
  rw [f _ hn,f _ hm,f _ sum] at e
  exact Units.ext (smul_left_injective k (show φ ≠ 0 from fun h => zero_ne_one (h ▸ ball.one))
    (e.symm.trans (one_smul k φ).symm))

theorem Ball.unique_reflected (ball : Ball O φ) (sd : SelfDual O ψ) (half : (2:P)⁻¹ ∈ O)
    (m : Vec I P) (h : op lc (-m) φ = op lc m φ) : op lc m φ = φ := by
  have f := sd.fixed lc half ball
  have nz : op lc m φ ≠ 0 := (op lc m).map_ne_zero_iff.mpr
    (fun e => zero_ne_one (e ▸ ball.one))
  have e : Theta.weight (phase ψ) (lattice O) m = Theta.weight (phase ψ) (lattice O) (-m) := by
    funext l
    apply smul_left_injective k nz
    have a := Theta.eigen (law lc) f (-m) l
    rw [h] at a
    exact (Theta.eigen (law lc) f m l).symm.trans a
  have mem := sd.separates m (-m) e
  apply f
  intro i
  have d := O.mul_mem half (mem i)
  rw [Pi.sub_apply,Pi.neg_apply,sub_neg_eq_add,← two_mul,inv_mul_cancel_left₀ (by norm_num)] at d
  exact d

theorem Ball.finite_orbit (ball : Ball O φ) (i : I) (sd : SelfDual O ψ)
    (half : (2:P)⁻¹ ∈ O) (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (g : GroupSp I P) : (Set.range fun m : lattice O (I := I) => translated lc g m.val φ).Finite := by
  have cp : IsCompact (lattice O (I := I)) := isCompact_pi_infinite fun _ => ball.compact i
  have : CompactSpace (lattice O (I := I)) := isCompact_iff_compactSpace.mp cp
  have c : Continuous (fun m : lattice O (I := I) => act g m.val) :=
    continuous_const.matrix_mulVec continuous_subtype_val
  exact ((ball.orbit i sd half lc).comp_continuous c).range_finite

end
end ACSP.Sp.Parameter
