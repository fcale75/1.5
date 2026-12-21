import ACSP.RowDescent

/-!
# The two rows of a quaternionic vector

Write each quaternion in the given basis as a matrix. In each row
keep the first column and multiply the second by G. The resulting
alternating form will be the fixed standard symplectic form.
-/
namespace ACSP.SplitUnitary
open Matrix Module Hermitian Sp
open scoped Matrix
noncomputable section
variable {I P D V : Type*} [Fintype I] [DecidableEq I] [Field P] [Ring D]
    [AddCommGroup V] [Module D V]

abbrev Two (P : Type*) := Matrix (Fin 2) (Fin 2) P
variable (δ : D ≃+* Two P) (b : Basis I D V) (G : GL I P)

def coeff (x : V) (l : I) : Two P := δ (b.equivFun x l)

def block (x : V) (i j : Fin 2) : I → P := fun l => coeff δ b x l i j

def row (x : V) (i : Fin 2) : Vec I P :=
  Sum.elim (block δ b x i 0) (G.val *ᵥ block δ b x i 1)

theorem row_add (x y : V) (i : Fin 2) :
    row δ b G (x+y) i = row δ b G x i + row δ b G y i := by
  have e (j : Fin 2) : block δ b (x+y) i j = block δ b x i j + block δ b y i j := by
    funext l
    simp [block,coeff]
  unfold row
  rw [e,e,mulVec_add]
  funext l
  cases l <;> rfl

omit [DecidableEq I] in
theorem block_mul (x : V) (a : D) (i j : Fin 2) :
    block δ b (a • x) i j =
      δ a i 0 • block δ b x 0 j + δ a i 1 • block δ b x 1 j := by
  funext l
  simp [block,coeff,Matrix.mul_apply,Fin.sum_univ_two]

theorem row_mul (x : V) (a : D) (i : Fin 2) :
    row δ b G (a • x) i = ∑ j, δ a i j • row δ b G x j := by
  unfold row
  rw [block_mul,block_mul,mulVec_add,mulVec_smul,mulVec_smul,Fin.sum_univ_two]
  funext l
  cases l <;> rfl

theorem row_injective : Function.Injective (row δ b G) := by
  intro x y e
  have fst (i : Fin 2) : block δ b x i 0 = block δ b y i 0 :=
    funext fun l => congrFun (congrFun e i) (.inl l)
  have snd (i : Fin 2) : block δ b x i 1 = block δ b y i 1 := by
    have h : G.val *ᵥ block δ b x i 1 = G.val *ᵥ block δ b y i 1 :=
      funext fun l => congrFun (congrFun e i) (.inr l)
    have z := congrArg (G.inv *ᵥ ·) h
    rwa [mulVec_mulVec,mulVec_mulVec,G.inv_val,one_mulVec,one_mulVec] at z
  apply b.equivFun.injective
  funext l
  apply δ.injective
  ext i j
  fin_cases j
  · exact congrFun (fst i) l
  · exact congrFun (snd i) l

def unpack (v : Fin 2 → Vec I P) : V := b.equivFun.symm fun l =>
  δ.symm (Matrix.of fun i j => if j = 0 then v i (.inl l) else
    (G.inv *ᵥ (v i ∘ Sum.inr)) l)

theorem unpack_row (v : Fin 2 → Vec I P) : row δ b G (unpack δ b G v) = v := by
  funext i
  have h : block δ b (unpack δ b G v) i 1 = G.inv *ᵥ (v i ∘ Sum.inr) := by
    funext l
    simp only [block,coeff,unpack,LinearEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    simp
  unfold row
  rw [h,mulVec_mulVec,G.val_inv,one_mulVec]
  funext l
  cases l with
  | inl l =>
    change block δ b (unpack δ b G v) i 0 l = _
    simp only [block,coeff,unpack,LinearEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    simp
  | inr l => rfl

def rows : V ≃+ (Fin 2 → Vec I P) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (row δ b G) (fun x y => funext (row_add δ b G x y)))
    ⟨row_injective δ b G,fun v => ⟨_,unpack_row δ b G v⟩⟩

end
end ACSP.SplitUnitary
