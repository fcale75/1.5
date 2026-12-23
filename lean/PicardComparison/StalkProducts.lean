import StalkFrames

/-! # The class of the sheaf, its tensor product and the principal relation -/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
variable {X : Scheme.{0}} (L : X.Line) {U V : X.Opens}
attribute [local instance] LineClassGroup.group
variable (P : PicardFunctor) (M : X.Line)

def send (P : PicardFunctor) (L : X.Line) := (P.pic X).cl (bundle L) (line L)

theorem cancel (u : X.Rawˣ) (x : X) {a b : X.Os x} (h : a * u.val x = b * u.val x) :
    a = b := (u.isUnit.map (Pi.evalRingHom X.Os x)).isRegular.right h

theorem tensor : Nonempty (TensorPairing (bundle L) (bundle M) (bundle (L * M))) := by
  obtain ⟨V,u,hx,hu⟩ := charts L
  obtain ⟨W,v,hy,hv⟩ := charts M
  let D : X → X.Opens := fun i => V i ⊓ W i
  have cov : LineAtlas.Covers D := fun x => ⟨x,hx x,hy x⟩
  have ha : ∀ i, L.RegOn (D i) (u i).val := fun i => (hu i).mono Set.inter_subset_left
  have hb : ∀ i, M.RegOn (D i) (v i).val := fun i => (hv i).mono Set.inter_subset_right
  have hc : ∀ i, (L*M).RegOn (D i) ((u*v) i).val := fun i => (ha i).mul (hb i)
  refine ⟨(atlas L u ha).pairing (atlas M v hb) (atlas (L*M) (u*v) hc) cov ?_⟩
  intro i j T a b
  apply X.germOs_ext
  intro x h
  apply cancel ((u*v) j) x
  rw [ratio (L*M) (u*v) hc a b x h,map_mul]
  change (u i).val x * (v i).val x = (_ * _) * ((u j).val x * (v j).val x)
  rw [mul_mul_mul_comm,ratio L u ha a b x h,ratio M v hb a b x h]

theorem send_mul : send P (L*M) = send P L + send P M :=
  P.tensor_class (line L) (line M) (line (L*M)) (tensor L M).some

theorem trivial_bundle (u : X.Rawˣ) (h : L.Reg u.val) : Nonempty (bundle L ≅ functions X) := by
  let W : Unit → X.Opens := fun _ => ⊤
  let t : Unit → X.Rawˣ := fun _ => u
  have ht : ∀ i, L.RegOn (W i) (t i).val := fun _ => h.regOn _
  refine LineAtlas.iso_of_ratio (atlas L t ht) (LineAtlas.trivial W)
    (fun x => ⟨(),by trivial⟩) ?_
  intro i j T a b
  rw [LineAtlas.trivial_ratio]
  apply X.germOs_ext
  intro x hx
  apply cancel (t j) x
  rw [ratio L t ht a b, map_one, one_mul]

theorem send_principal (u : X.Rawˣ) : send P (X.principalLine u) = 0 := by
  have e : send P (X.principalLine u) = send P (1 : X.Line) :=
    ((P.pic X).iso _ _ _ _).mpr ⟨(trivial_bundle _ u (X.reg_principalLine u)).some ≪≫
      (trivial_bundle (1 : X.Line) 1 (LineBundle.reg_one _)).some.symm⟩
  rw [e]
  apply add_right_cancel (b := send P (1 : X.Line))
  rw [← send_mul,one_mul,zero_add]

def toClasses (P : PicardFunctor) (X : Scheme.{0}) : X.Pic →+ (P.pic X).A :=
  Scheme.Pic.lift (send P) (fun A B => send_mul A P B) (by
    intro A B h
    obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp h
    rw [send_mul,send_principal,zero_add])

theorem toClasses_pic : toClasses P X (X.pic L) = send P L := Scheme.Pic.lift_pic ..

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines
