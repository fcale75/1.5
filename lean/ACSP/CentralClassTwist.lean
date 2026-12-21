import ACSP.LocalClassEigen

/-! # Twisting class functions by the scalar reduced norm

The base point y makes the change of variables fix y. This lets us recover
invariance pointwise even when the change of variables is not surjective. -/
namespace ACSP.ClassSet.CentralTwist
open DoubleCoset
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {K : Type} [Field K] {Γ : Subgroup A} {V : OpenSubgroup A}
    {c : A →* A} (ct : Continuous c) (z : ∀ x a, Commute (c x) a)
    (rat : ∀ x ∈ Γ, c x ∈ Γ)

def level (ct : Continuous c) (V : OpenSubgroup A) :=
  V ⊓ OpenSubgroup.comap c ct V

theorem compact (cv : IsCompact (V : Set A)) : IsCompact (level ct V : Set A) :=
  cv.of_isClosed_subset (level ct V).isClosed fun _ h => h.1

omit [IsTopologicalGroup A] in
theorem central_normal {t : A} (h : ∀ a, Commute t a) :
    t ∈ Subgroup.normalizer (V : Set A) := by
  apply Subgroup.mem_normalizer_iff''.mpr
  intro a
  rw [mul_assoc, ← (h a).eq, inv_mul_cancel_left]

def twistMap (z : ∀ x a, Commute (c x) a) (n : ℕ) : A →* A where
  toFun x := x * c x ^ n
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,(z x (c y)).mul_pow, mul_assoc, ← mul_assoc y, ← ((z x y).pow_left n).eq]
    simp only [mul_assoc]

def move (z : ∀ x a, Commute (c x) a) (n : ℕ) (y x : A) :=
  twistMap z n x * (c y ^ n)⁻¹

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem move_self (n : ℕ) (y : A) : move z n y y = y :=
  mul_inv_cancel_right _ _

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem move_mul (n : ℕ) (y x a : A) :
    move z n y (x*a) = move z n y x * twistMap z n a := by
  unfold move
  rw [map_mul,mul_assoc,mul_assoc,((z y (twistMap z n a)).pow_left n).inv_left.eq]

def change (ct : Continuous c) (z : ∀ x a, Commute (c x) a) (n : ℕ) (y : A)
    (f : Classes Γ V.toSubgroup → K) : Classes Γ (level ct V).toSubgroup → K :=
  fun b => f (mk Γ V.toSubgroup (move z n y b.out))

omit [Field K] [IsTopologicalGroup A] in
include rat in
theorem change_mk (n : ℕ) (y : A) (f : Classes Γ V.toSubgroup → K) (x : A) :
    change ct z n y f (mk Γ (level ct V).toSubgroup x) =
      f (mk Γ V.toSubgroup (move z n y x)) := by
  unfold change
  obtain ⟨γ,hγ,u,hu,e⟩ := mk_out_eq_mul Γ (level ct V).toSubgroup x
  apply congrArg f
  symm
  apply DoubleCoset.eq.mpr
  refine ⟨twistMap z n γ,Γ.mul_mem hγ (Γ.pow_mem (rat γ hγ) n),
    twistMap z n u,V.mul_mem hu.1 (V.pow_mem hu.2 n),?_⟩
  rw [e,move_mul]
  unfold move
  rw [map_mul,mul_assoc (twistMap z n γ)]

omit [IsTopologicalGroup A] in
theorem eigen_pow {t : A} (ht : ∀ a, Commute t a)
    {f : Classes Γ V.toSubgroup → K} {b : K}
    (h : translate K Γ V.toSubgroup t f = b • f) (n : ℕ) (x : A) :
    f (mk Γ V.toSubgroup (x*t^n)) = b^n * f (mk Γ V.toSubgroup x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← translate_apply (central_normal (V := V) ht) f, h,
      Pi.smul_apply,smul_eq_mul,ih,← mul_assoc,pow_succ']

omit [Field K] [IsTopologicalGroup A] in
include rat in
theorem recover (n : ℕ) {d : A} (hd : c d = 1) (f : Classes Γ V.toSubgroup → K)
    (h : ∀ y x, change ct z n y f (mk Γ (level ct V).toSubgroup (x*d)) =
      change ct z n y f (mk Γ (level ct V).toSubgroup x)) (x : A) :
    f (mk Γ V.toSubgroup (x*d)) = f (mk Γ V.toSubgroup x) := by
  have e := h x x
  rw [change_mk ct z rat, change_mk ct z rat, move_mul, move_self] at e
  simpa [twistMap,hd] using e

omit [IsTopologicalGroup A] in
include rat in
theorem change_term (n : ℕ) (y x : A)
    {f : Classes Γ V.toSubgroup → K} {t : A} {b : K}
    (h : translate K Γ V.toSubgroup (c t) f = b • f)
    {d : A} (hd : d ∈ doubleCoset t (level ct V).toSubgroup (level ct V).toSubgroup) :
    change ct z n y f (mk Γ (level ct V).toSubgroup (x*d)) =
      b^n * f (mk Γ V.toSubgroup (move z n y x * d)) := by
  rw [change_mk ct z rat,move_mul,← eigen_pow (z t) h]
  apply congrArg f
  symm
  apply DoubleCoset.eq.mpr
  obtain ⟨u,hu,v,hv,e⟩ := mem_doubleCoset.mp hd
  refine ⟨1,Γ.one_mem,_,V.pow_mem (V.mul_mem hu.2 hv.2) n,?_⟩
  change _ * (d * c d ^ n) = _
  rw [e,map_mul,map_mul,(z u (c t)).eq,mul_assoc (c t),(z t _).mul_pow]
  simp only [one_mul,mul_assoc]

end
end ACSP.ClassSet.CentralTwist
