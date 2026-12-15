module

public import Durer.AsymptoticCapBridge.TwoStrongTwoWeakBridge
public import Durer.Champions.Tet70ZeroDeg3.Weak.Data
public import Durer.Champions.Tet70ZeroDeg3.Weak.Clauses
public import Durer.Champions.Tet70ZeroDeg3.Weak.OrigCert
public import Durer.Champions.Tet70ZeroDeg3.Weak.Replay
public import Durer.Champions.Tet70ZeroDeg3.Weak.PathCert0
public import Durer.Champions.Tet70ZeroDeg3.Weak.PathCert1
public import Durer.Champions.Tet70ZeroDeg3.Weak.PathCert2

public section

namespace Durer.Champions.Tet70ZeroDeg3.Weak

open Durer Durer.Interval Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

theorem hAllPathCerts : ∀ cert ∈ weakCerts, checkWeakPathCert weakC weakPtsI weakDist3I cert = true := by
  intro cert hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hlen : weakCerts.length = 61 := by decide
  by_cases h0 : i < 21
  · have hm : weakCerts[i] ∈ (weakCerts.drop 0).take 21 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 0, by simp; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    exact List.all_eq_true.mp hPathCert_0 _ hm
  by_cases h1 : i < 42
  · have hm : weakCerts[i] ∈ (weakCerts.drop 21).take 21 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 21, by simp; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    exact List.all_eq_true.mp hPathCert_1 _ hm
  · have hm : weakCerts[i] ∈ (weakCerts.drop 42).take 19 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 42, by simp; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    exact List.all_eq_true.mp hPathCert_2 _ hm

theorem hWeak_noNet (pts : ℝ → Fin weakC.n → E3)
    (hcont : ∀ v : Fin weakC.n, ContinuousAt (fun s => pts s v) 0)
    (hpts0 : ∀ v : Fin weakC.n, Mem3 weakP (pts 0 v) (weakPtsI v)) :
    ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ : Finset E3 → E3 → E2, ¬ IsNet (weakC.faceFinsets (pts s)) φ :=
  weakCap_no_isNet_near_zero weakC pts hcont weakPtsI weakDist3I hpts0
    hWeakBasic hWeakFDist hWeakShared weakNbrs hWeakNbrs weakVarOf weakCerts
    hAllPathCerts clauseDB nOrig nTotal (by decide) hOrig hReplay hEmptyClause

end Durer.Champions.Tet70ZeroDeg3.Weak

end
