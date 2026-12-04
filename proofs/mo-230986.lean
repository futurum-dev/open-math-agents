import OMAStatements.S_mo_230986
open OMA.S_mo_230986
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_230986.main := by
  constructor
  · rintro ⟨a,b,c⟩
    simp [recover,cob,adw,w,E,F,H,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> constructor <;> ring_nf <;> simp
  · intro δ hd
    have hr : recover δ = (0,0,1/2) := by
      unfold recover
      rw [(hd (0,0) (0,1)).2.2, (hd (0,0) (1,0)).2.2, (hd (0,0) (0,1)).1]
      norm_num [w,H,E]
    constructor
    · rintro X (rfl|rfl|rfl) <;> ext ⟨i,j⟩ ⟨k,l⟩ <;> rw [hr] <;>
        (first | rw [(hd _ _).1] | rw [(hd _ _).2.1] | rw [(hd _ _).2.2]) <;>
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [cob,adw,w,E,F,H,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
    · intro g _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bracket,hr,trw,w,E,F,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
