module

public import CrossZero.RadiusInverse

@[expose] public section

/-! The actual conjugacy, including the sign of the change of time. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def mat (u : QuadField) (z : Plane) : Plane :=
  (a u * z.1 + u.q02 * z.2, u.q20 * z.1 + n u * z.2)

def affineOf (u : QuadField) (hd : determinant u ≠ 0) : Aff where
  toFun := changePoint u
  invFun z := (determinant u)⁻¹ • adj u (z - (u.q01,u.p00))
  left_inv z := by
    ext <;> simp [changePoint,adj] <;> field_simp <;> unfold determinant <;> ring
  right_inv z := by
    ext <;> simp [changePoint,adj] <;> field_simp <;> unfold determinant <;> ring
  linear :=
    { toFun := mat u
      invFun z := (determinant u)⁻¹ • adj u z
      left_inv z := by
        ext <;> simp [mat,adj] <;> field_simp <;> unfold determinant <;> ring
      right_inv z := by
        ext <;> simp [mat,adj] <;> field_simp <;> unfold determinant <;> ring
      map_add' z w := by ext <;> simp [mat] <;> ring
      map_smul' c z := by ext <;> simp [mat] <;> ring }
  map_vadd' z w := by ext <;> simp [changePoint,mat] <;> ring

def affine (u : QuadField) : Aff :=
  if h : determinant u ≠ 0 then affineOf u h else AffineEquiv.refl ℝ Plane

lemma affine_apply {u : QuadField} (hd : determinant u ≠ 0) (z : Plane) :
    affine u z = changePoint u z := by rw [affine,dite_eq_left hd]; rfl

lemma affine_linear {u : QuadField} (hd : determinant u ≠ 0) (z : Plane) :
    (affine u).linear z = mat u z := by rw [affine,dite_eq_left hd]; rfl

lemma mat_adj (u : QuadField) (z : Plane) :
    mat u (adj u z) = determinant u • z := by
  ext <;> simp [mat,adj,determinant] <;> ring

def rate (u : QuadField) := (s u * determinant u)⁻¹

lemma push_build {u : QuadField} (hd : determinant u ≠ 0) (hs : s u ≠ 0) :
    (build u).pushforward (affine u) (rate u) = (par u).field := by
  apply QuadField.ext_of_eval_eq
  intro z
  rw [QuadField.pushforward_eval,build_eval,← affine_apply hd,
    AffineEquiv.apply_symm_apply,map_smul,affine_linear hd,mat_adj,
    smul_smul,smul_smul,rate,mul_assoc,inv_mul_cancel₀ (mul_ne_zero hs hd),one_smul]

lemma regular : ∀ᶠ u in 𝓝 (0 : QuadField), 0 < determinant u ∧ 0 < s u := by
  have hd : Continuous determinant := by unfold determinant a n; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  exact (hd.continuousAt.eventually (lt_mem_nhds (by simp [determinant,a,n]))).and
    (hs.continuousAt.eventually (lt_mem_nhds (by simp [s])))

lemma conjugacy : ∀ᶠ u in 𝓝 (0 : QuadField), 0 < rate u ∧
    (build u).pushforward (affine u) (rate u) = (par u).field := by
  filter_upwards [regular] with u h
  exact ⟨inv_pos.mpr (mul_pos h.2 h.1), push_build h.1.ne' h.2.ne'⟩

lemma point_tendsto (z : Plane) : Tendsto (fun u => affine u z) (𝓝 0) (𝓝 z) := by
  have h : Continuous (fun u => changePoint u z) := by unfold changePoint a n; fun_prop
  have ht : Tendsto (fun u => changePoint u z) (𝓝 0) (𝓝 z) := by
    simpa [changePoint,a,n] using h.tendsto 0
  exact ht.congr' (regular.mono fun _ hu => (affine_apply hu.1.ne' z).symm)

lemma mat_tendsto (z : Plane) :
    Tendsto (fun u => (affine u).linear z) (𝓝 0) (𝓝 z) := by
  have h : Continuous (fun u => mat u z) := by unfold mat a n; fun_prop
  have ht : Tendsto (fun u => mat u z) (𝓝 0) (𝓝 z) := by
    simpa [mat,a,n] using h.tendsto 0
  exact ht.congr' (regular.mono fun _ hu => (affine_linear hu.1.ne' z).symm)

lemma action_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ u in 𝓝 0,
    ∀ z : PoincareDisc, dist (poincareAction (affine u) z) z < ε :=
  tendsto_poincareAction_uniform (point_tendsto _) (mat_tendsto _) (mat_tendsto _) ε he

end CrossZero.Radius
