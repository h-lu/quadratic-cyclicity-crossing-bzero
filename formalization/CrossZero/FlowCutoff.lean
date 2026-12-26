module

public import CrossZero.FlowGraph
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! Localizing the time graph on a compact part of a chart.
The extension is zero outside a slightly enlarged open set. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  {n : ℕ} {K : Set E}

lemma cutoff (hK : IsCompact K) {f : E → F} (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ (∀ x ∈ K, g =ᶠ[𝓝 x] f) ∧
      (∃ R : ℝ, ∀ x, R < ‖x‖ → g x = 0) ∧ (∀ x, f x = 0 → g x = 0) := by
  let O := {x | ContDiffAt ℝ n f x}
  have ho : IsOpen O := isOpen_iff_mem_nhds.mpr fun x (hx : ContDiffAt ℝ n f x) =>
    hx.eventually (by simp)
  obtain ⟨U,hu,hku,huo,hc⟩ := exists_open_between_and_isCompact_closure hK ho (fun x hx => hf x hx)
  obtain ⟨V,hv,hkv,hvu⟩ := hK.exists_isOpen_closure_subset (hu.mem_nhdsSet.mpr hku)
  obtain ⟨χ,hχ,_,hχu,hχv⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hu
    isClosed_closure hvu
  have hz (x) (hx : x ∉ U) : χ x = 0 := Function.notMem_support.mp (by rwa [hχu])
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  refine ⟨fun x => χ x • f x,contDiff_iff_contDiffAt.mpr ?_,?_,⟨R,?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ closure U
    · exact (hχ.contDiffAt.of_le (by simp)).smul (huo hx)
    · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact (congrArg (fun a : ℝ => a • f y) (hz y (fun h => hy (subset_closure h)))).trans
        (zero_smul _ _)
  · intro x hx
    filter_upwards [hv.mem_nhds (hkv hx)] with y hy
    rw [(hχv y).mp (subset_closure hy),one_smul]
  · intro x hx
    dsimp only
    rw [hz x (fun h => hx.not_ge (hR x (subset_closure h))),zero_smul]
  · intro x hx
    dsimp only
    rw [hx,smul_zero]

variable [FiniteDimensional ℝ F] {b : Base E} {W : ℝ × E × F → E × F}
    {ε : ℝ}

lemma localize (b : Base E) {S : Set (E × F)} (hS : IsCompact S)
    (hs : ∀ z ∈ S, ContDiffAt ℝ (n+1 : ℕ) W (0,z))
    (h0 : ∀ z ∈ S, W (0,z) = b.linear F z) :
    ∃ W' : ℝ × E × F → E × F, (∃ R, Family b W' n R) ∧
      ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ S, W' (a,z) = W (a,z) := by
  let f (p : ℝ × E × F) := W p - W (0,p.2)
  have hc : IsCompact ({(0:ℝ)} ×ˢ S) := isCompact_singleton.prod hS
  have hf (p) (hp : p ∈ ({(0:ℝ)} ×ˢ S)) : ContDiffAt ℝ (n+1 : ℕ) f p := by
    rcases p with ⟨a,z⟩
    obtain ⟨ha,hz⟩ := hp
    rw [show a = 0 from ha]
    exact (hs z hz).sub ((hs z hz).comp (f := fun q : ℝ × E × F => (0,q.2))
      _ (contDiffAt_const.prodMk contDiffAt_snd))
  obtain ⟨g,hg,hgf,⟨R,hR⟩,hz⟩ := cutoff hc hf
  let W' (q : ℝ × E × F) := b.linear F q.2 + g q
  have hW : Family b W' n R := by
    refine ⟨((b.linear F).contDiff.comp contDiff_snd).add hg,fun z => ?_,fun a z hz => ?_⟩
    · exact (congrArg (b.linear F z + ·) (hz (0,z) (sub_self _))).trans (add_zero _)
    · exact (congrArg (b.linear F z + ·) (hR (a,z) (hz.trans_le (norm_snd_le (a,z))))).trans (add_zero _)
  refine ⟨W',⟨R,hW⟩,?_⟩
  have he : ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ S, g (a,z) = f (a,z) := by
    apply hS.eventually_forall_of_forall_eventually
    exact fun z hz => hgf (0,z) ⟨rfl,hz⟩
  filter_upwards [he] with a ha z hz
  dsimp [W']
  rw [ha z hz]
  dsimp [f]
  rw [h0 z hz]
  abel

lemma local_graph (b : Base E) (hK : IsCompact K) (hε : 0 < ε)
    (hs : ∀ x ∈ K, ∀ v : F, ‖v‖ ≤ ε → ContDiffAt ℝ (n+1 : ℕ) W (0,x,v))
    (h0 : ∀ x ∈ K, ∀ v : F, ‖v‖ ≤ ε → W (0,x,v) = (b.D x,v)) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∃ u : E → F, ContDiff ℝ (n+1 : ℕ) u ∧
      Lip 1 u ∧ (∀ x, ‖u x‖ ≤ ε) ∧ ∀ x ∈ K, Tangent (fieldAt W a) u x ∧
        ∀ v, ‖v‖ ≤ ε → W (a,x,v) = 0 → u x = v := by
  obtain ⟨W',⟨R,hR⟩,he⟩ := localize (W := W) b (hK.prod (isCompact_closedBall (0:F) ε))
    (fun z hz => hs _ hz.1 _ (mem_closedBall_zero_iff.mp hz.2))
    (fun z hz => h0 _ hz.1 _ (mem_closedBall_zero_iff.mp hz.2))
  filter_upwards [hR.graph hε,he] with a ha he'
  obtain ⟨u,hg⟩ := ha
  refine ⟨u,hg.smooth,hg.lip,hg.bound,fun x hx => ⟨?_,fun v hv hz => ?_⟩⟩
  · have h := hg.tangent x
    unfold Tangent fieldAt at *
    rw [he' (x,u x) ⟨hx,mem_closedBall_zero_iff.mpr (hg.bound x)⟩] at h
    exact h
  · exact hg.equilibrium (z := (x,v)) ((he' _ ⟨hx,mem_closedBall_zero_iff.mpr hv⟩).trans hz)

end CrossZero.Fiber
