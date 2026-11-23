(** Regressions recording hypotheses that no module satisfies.

    - [OriginalHypotheses]: two hypotheses of the original theorem
      ([StfStd.stf_std_equiv] at commit 92be115) are false for every module.
    - [InstanceOnly]: the repaired [ModuleWf] has no inhabitant for a module
      containing a single instance with a connected input. *)

Require Import Coq.Lists.List Coq.Arith.PeanoNat.
Import ListNotations.
Require Import Lib.Lib Lang.Syntax Lang.Semantics.
Require Import Lang.Equiv.Standard Lang.Equiv.TrsProc Lang.Equiv.ProcUpdGraph
  Lang.Equiv.StfStd Lang.Equiv.ModuleEquivalence Lang.Equiv.ClockEquivalence.

Set Implicit Arguments.

Section OriginalHypotheses.
  Context `{sz_ops} `{vid_ops} `{array_ops hmap}.
  Variables (decls: Decls) (funcs: Funcs) (mtrss: MTrss).

  (** The original [ProcsOk] required [ProcWf], hence [ProcWfExecSucc], for
      every process in [getProcInputClk :: mprocs]. The input/clock
      placeholder always returns [Sret ([], [])], so it never satisfies it. *)
  Lemma input_clk_not_succ: ~ ProcWfExecSucc decls funcs mtrss getProcInputClk.
  Proof.
    intros Hsucc; specialize (Hsucc HMapEmpty); cbn in Hsucc.
    destruct Hsucc as [Hne _]; apply Hne; reflexivity.
  Qed.

  (** The original [ExecTimeSlotProg] (part of [StdOk]), copied from commit
      92be115. No [ExecTimeSlot] constructor applies when both regions are
      non-empty, so it is false for every process list. *)
  Definition OrigExecTimeSlotProg (procs: Processes): Prop :=
    forall s1 acts nbas, exists s2, ExecTimeSlot decls funcs mtrss procs s1 acts nbas s2.

  Lemma orig_prog_false: forall procs, ~ OrigExecTimeSlotProg procs.
  Proof.
    intros procs Hprog.
    destruct (Hprog HMapEmpty [Some EventClkPosedge] [Some EventClkPosedge]) as [s2 Hslot].
    inversion Hslot; subst; unfold nilR in *; destruct procs; cbn in *; congruence.
  Qed.
End OriginalHypotheses.

Module InstanceOnly.
  #[local] Instance ids: vid_t_c := {| vid_t := nat |}.
  #[local] Instance idops: vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
  #[local] Existing Instance SZ_sz_ops.
  #[local] Existing Instance hmap_array_ops.

  Definition port (dir: VPortDirection) (id: nat): VAnsiPortDecl :=
    VAnsiPortDeclVar (Some (VVarPortHeaderO (Some dir)
      (VDataTypeIntVec VLogic VPackedDimsNil))) id.
  Definition ports := VAnsiPortDeclsCons (port VPortDirectionInput 0%nat)
    (VAnsiPortDeclsOne (port VPortDirectionOutput 1%nat)).

  (** [child c (.i(a), .o(y))], where the child's output is constant. *)
  Definition child: MTrs :=
    {| mtrs_input_vids := [10%nat]; mtrs_output_vids := [11%nat];
       mtrs_func := fun _ _ => (HMapEmpty, HMapStr [(11%nat, HMapBits szF0)]) |}.
  Definition inst := VModuleInsOne 12%nat VParamValueAssignsNil
    (VHierInsOne 13%nat (VPortConnsNamed
      (VNamedPortConnsCons (VNamedPortConnE 10%nat (VExprId 0%nat))
        (VNamedPortConnsOne (VNamedPortConnE 11%nat (VExprId 1%nat)))))).
  Definition circuit := VModuleDeclAnsi 4%nat VParamPortsNil ports
    (VModuleItemsOne (VModuleItemNonPort (VNonPortModuleOrGenerateItem
      (VModuleOrGenerateItemIns inst)))).
  Definition ds := declsVModuleDecl circuit.
  Definition fs: Funcs := fmapEmpty.
  Definition ms: MTrss := fun _ => Sret child.
  Definition ps := moduleProcs ds ms circuit.
  Definition proc := hd getProcInputClk ps.

  Example instance_is_only_process: ps = [proc].
  Proof. reflexivity. Qed.
  Example instance_sensitive_to_input: trig_stv (proc_trig proc) = [0%nat].
  Proof. reflexivity. Qed.

  (** Input [a] is absent, yet the instance runs: [trsVModuleInsMTrsInputs]
      skips missing input ports. *)
  Definition no_input: State := HMapStr [(13%nat, HMapEmpty)].
  Example runs_without_input:
    trsProc ds fs ms proc no_input =
      Sret (HMapStr [(1%nat, HMapBits szF0)], HMapStr [(13%nat, HMapEmpty)]).
  Proof. reflexivity. Qed.

  Lemma not_source_wf: ~ ProcSourceWf ds fs ms proc.
  Proof.
    intros [_ Hsucc]; specialize (Hsucc no_input).
    rewrite runs_without_input in Hsucc; destruct Hsucc as [_ Hpresent].
    inversion Hpresent as [|x l Hx _]; apply Hx; reflexivity.
  Qed.

  (** Hence no [ModuleWf] exists, whatever [VI] and [VF] are. *)
  Theorem no_module_wf: forall VI VF, ModuleWf ds fs ms ps VI VF -> False.
  Proof.
    intros VI VF M; pose proof (module_processes M) as Hp.
    inversion Hp as [|x l _ Hrest]; inversion Hrest as [|y l' Hy _].
    destruct Hy as [Hnil|Hwf]; [discriminate Hnil|exact (not_source_wf Hwf)].
  Qed.
End InstanceOnly.
