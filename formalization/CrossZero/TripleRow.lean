module

public import CrossZero.TripleInterval
public import CrossZero.AwaySharp

@[expose] public section

/-! An algebraic family on the two three-cycle rows. Its free
parameters are a fixed b and a single variable drift. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

structure Row (p : Params) : Prop where
  pos : 0 < p.α
  gap : Bstar p.k < p.B
  num : p.n = 3

lemma Row.phase (r : Row p) : 0 < p.phaseDefect :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (abs_pos.mpr r.pos.ne')
    (abs_pos.mpr (sub_pos.mpr r.gap).ne'))

lemma Row.threshold (r : Row p) (hk : 0 ≤ p.k) :
    0 < p.B ∧ p.k < kInf p.B p.α := by
  have hn := r.num
  rw [Params.n,bound,ite_eq_right (fun h => h.2.1.not_ge hk)] at hn
  split at hn
  next h => exact ⟨h.2.1,h.2.2.2⟩
  split_ifs at hn <;> contradiction

lemma narrow (he : 0 < ε) :
    ∀ᶠ p : Params in 𝓝 0, Row p → p.k < ε*p.α^2 := by
  have ht : Tendsto (fun p : Params => p.B) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [ht.eventually (Wedge.bound_two (1/Real.sqrt ε))] with p hp r
  by_contra! hh
  have h := Corner.sector he hh
  have hu : p.n ≤ 2 := hp _ _ h.1 h.2
  rw [r.num] at hu
  contradiction

def skew (K k : ℝ) := gain k * (q₀ k ^ 2-K)

lemma skew_c (K : ℝ) : ContinuousAt (skew K) 0 := by
  have hq : ContinuousAt q₀ 0 := by unfold q₀;fun_prop (disch := norm_num)
  exact gain_smooth.continuousAt.mul ((hq.pow 2).sub continuousAt_const)

structure Pick (K d : ℝ) (p : Params) : Prop extends Row p where
  odd : p.b+p.α*q₀ p.k = p.signedPhase*skew K p.k
  drift : |p.δ| ≤ p.signedPhase*d*gain p.k

lemma Row.signed (r : Row p) : 0 < p.signedPhase := mul_pos r.pos (sub_pos.mpr r.gap)

lemma Pick.phase_eq (s : Pick K d p) :
    p.phaseDefect = p.signedPhase*(|skew K p.k|+1) := by
  rw [Params.phaseDefect,s.odd,abs_mul,abs_of_pos s.signed,abs_of_pos s.pos,
    abs_of_pos (sub_pos.mpr s.gap),mul_add,mul_one]
  rfl

def trial (K : ℝ) (x : Space) (u : ℝ) : Params := chart K u (coords x)

lemma trial_c (K : ℝ) (x : Space) : Continuous (trial K x) := by
  unfold trial chart
  fun_prop

lemma trial_near (K d : ℝ) {A : Params → Prop} (ha : ∀ᶠ p in 𝓝 (0:Params), A p) :
    ∀ᶠ x in 𝓝 (0:Space), ∀ u ∈ Icc (-d) d, A (trial K x u) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u _
  exact ((model_near K u).comp ((coords_limit.comp continuousAt_fst.tendsto).prodMk_nhds
    continuousAt_snd.tendsto)).eventually ha

lemma trial_data (K d : ℝ) :
    ∀ᶠ x : Space in 𝓝 0, 0 < x.2.2 → bound x.1 x.2.1 x.2.2 = 3 →
      0 < (coords x).2.1 ∧ ∀ u ∈ Icc (-d) d, Pick K d (trial K x u) ∧
        (trial K x u).δ = (trial K x u).signedPhase*u*gain (trial K x u).k ∧
        trial K x u = chosen x (trial K x u).b (trial K x u).δ := by
  filter_upwards [gain_near,thin_gap] with x hx hs ha hn
  have hg : Bstar x.2.1 < x.1 := by
    unfold bound at hn
    split at hn
    next h => exact h.2.2
    split at hn
    next h => exact hs h.2.1 h.2.2.2
    split_ifs at hn <;> contradiction
  have he : Mixed.gap x.1 x.2.1 = (x.1-Bstar x.2.1)*gain x.2.1 := by
    rw [Mixed.gap,sub_mul,star_mul hx.1]
  refine ⟨he.trans_gt (mul_pos (sub_pos.mpr hg) hx.2),?_⟩
  intro u hu
  have hb : (trial K x u).B = x.1 := by
    simp [trial,chart,coords,Params.B,Mixed.gap,hx.2.ne']
  have hr : Row (trial K x u) := ⟨ha,by rw [hb];exact hg,by rw [Params.n,hb];exact hn⟩
  have hδ : (trial K x u).δ = (trial K x u).signedPhase*u*gain (trial K x u).k := by
    rw [Params.signedPhase,hb]
    change x.2.2*Mixed.gap x.1 x.2.1*u = x.2.2*(x.1-Bstar x.2.1)*u*gain x.2.1
    rw [he]
    ring
  refine ⟨⟨hr,?_,?_⟩,hδ,prescribed K u hx.2 _⟩
  · rw [Params.signedPhase,hb]
    change -x.2.2*q₀ x.2.1+x.2.2*Mixed.gap x.1 x.2.1*(q₀ x.2.1^2-K)+x.2.2*q₀ x.2.1 =
      x.2.2*(x.1-Bstar x.2.1)*skew K x.2.1
    rw [he,skew]
    ring
  rw [hδ,abs_mul,abs_mul,abs_of_pos hr.signed,abs_of_pos (show 0 < gain (trial K x u).k from hx.2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hr.signed.le) hx.2.le

end CrossZero.Realization
