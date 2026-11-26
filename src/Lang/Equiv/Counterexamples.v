(** Regressions recording hypotheses that no module satisfies.

    - [OriginalHypotheses]: two hypotheses of the original theorem
      ([StfStd.stf_std_equiv] at commit 92be115) are false for every module.
    - [InstanceGeneral]: the repaired [ModuleWf] has no inhabitant for any
      module containing a top-level instance whose input ports read a
      variable, provided its output ports go to lvalues and it runs in some
      state ([instance_no_module_wf]).
    - [InstanceOnly]: a concrete module with one such instance, showing the
      hypotheses of [instance_no_module_wf] are satisfiable. *)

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

(** General form of [InstanceOnly.no_module_wf] for the repaired [ModuleWf]
    (upstream commit 809e8ed). [trsVModuleInsMTrsInput] skips input ports
    whose value is missing, so an instance never needs its inputs to run. *)
Section InstanceGeneral.
  Context `{sz_ops} `{vid_ops} `{array_ops hmap}.
  Variables (decls: Decls) (funcs: Funcs) (mtrss: MTrss).

  Definition succeeds {A F} (r: sf A F): bool :=
    match r with Sret _ => true | Fail _ => false end.

  (** Input binding never fails: every failure falls back via [~>]. *)
  Lemma input_total: forall cpos ifw ivids npc inputs,
    succeeds (trsVModuleInsMTrsInput decls funcs cpos ifw ivids npc inputs) = true.
  Proof.
    intros cpos ifw ivids npc inputs.
    destruct npc as [vid|vid ie|]; cbn; [| |reflexivity].
    - destruct (List.find (vid_eqb vid) ivids); cbn; [|reflexivity].
      lazymatch goal with |- succeeds (match ?x with _ => _ end) = _ => destruct x end; reflexivity.
    - destruct (List.find (vid_eqb vid) ivids); cbn; [|reflexivity].
      lazymatch goal with |- succeeds (match ?x with _ => _ end) = _ => destruct x end; reflexivity.
  Qed.

  Lemma inputs_total: forall cpos ifw ivids npcs inputs,
    succeeds (trsVModuleInsMTrsInputs decls funcs cpos ifw ivids npcs inputs) = true.
  Proof.
    intros cpos ifw ivids npcs.
    induction npcs as [npc|npc npcs IH]; intros inputs; cbn; [apply input_total|].
    pose proof (input_total cpos ifw ivids npc inputs) as Hi.
    destruct (trsVModuleInsMTrsInput _ _ _ _ _ _ _); [apply IH|discriminate].
  Qed.

  (** Output ports must be connected to lvalue-shaped expressions (as
      Verilog requires). Otherwise [trsVAssignV] fails exactly when the child
      drives that port, so success would depend on the child's outputs. *)
  Definition LvShape (e: @VExpr vid_t): Prop :=
    match e with
    | VExprId _ | VExprHier _ _ | VExprPriSelect _ _ => True
    | _ => False
    end.

  Definition OutConnOk (ovids: list vid_t) (npc: @VNamedPortConn vid_t): Prop :=
    match npc with
    | VNamedPortConnE vid oe => List.find (vid_eqb vid) ovids <> None -> LvShape oe
    | _ => True
    end.

  Fixpoint OutConnsOk (ovids: list vid_t) (npcs: @VNamedPortConns vid_t): Prop :=
    match npcs with
    | VNamedPortConnsOne npc => OutConnOk ovids npc
    | VNamedPortConnsCons npc npcs' => OutConnOk ovids npc /\ OutConnsOk ovids npcs'
    end.

  Ltac split_innermost :=
    repeat match goal with
           | |- context [match ?x with _ => _ end] =>
               lazymatch x with
               | context [match _ with _ => _ end] => fail
               | _ => destruct x; cbn
               end
           end.

  (** Given that, whether output binding succeeds depends neither on the
      state nor on the child's outputs: only on [decls], [ctxs] and the ports. *)
  Lemma output_indep: forall ctxs cpos ovids npc ifw1 ifw2 o1 o2,
    OutConnOk ovids npc ->
    succeeds (trsVModuleInsMTrsOutput decls funcs ctxs cpos ifw1 ovids npc o1) =
    succeeds (trsVModuleInsMTrsOutput decls funcs ctxs cpos ifw2 ovids npc o2).
  Proof.
    intros ctxs cpos ovids npc ifw1 ifw2 o1 o2 Hok.
    destruct npc as [vid|vid oe|]; cbn; [| |reflexivity].
    - split_innermost; reflexivity.
    - cbn in Hok.
      destruct (List.find (vid_eqb vid) ovids) as [x|] eqn:Hf;
        [|destruct oe; reflexivity].
      assert (Hs: LvShape oe) by (apply Hok; discriminate).
      destruct oe; cbn in Hs; try contradiction; cbn;
        split_innermost; reflexivity.
  Qed.

  Lemma outputs_indep: forall ctxs cpos ovids npcs ifw1 ifw2 o1 o2,
    OutConnsOk ovids npcs ->
    succeeds (trsVModuleInsMTrsOutputs decls funcs ctxs cpos ifw1 ovids npcs o1) =
    succeeds (trsVModuleInsMTrsOutputs decls funcs ctxs cpos ifw2 ovids npcs o2).
  Proof.
    intros ctxs cpos ovids npcs ifw1 ifw2 o1 o2 Hok.
    induction npcs as [npc|npc npcs IH]; cbn in Hok |- *; [apply output_indep; exact Hok|].
    destruct Hok as [Hok1 Hok2]; specialize (IH Hok2).
    pose proof (output_indep ctxs cpos ovids npc ifw1 ifw2 o1 o2 Hok1) as Hn.
    destruct (trsVModuleInsMTrsOutput _ _ _ _ ifw1 _ _ o1),
      (trsVModuleInsMTrsOutput _ _ _ _ ifw2 _ _ o2); cbn in *;
      try discriminate; [|reflexivity].
    destruct (trsVModuleInsMTrsOutputs _ _ _ _ ifw1 _ _ o1),
      (trsVModuleInsMTrsOutputs _ _ _ _ ifw2 _ _ o2); cbn in *; congruence.
  Qed.

  (** An instance needs only its own sub-state to run: if it runs in [s],
      it also runs in the state holding nothing but that sub-state. *)
  Lemma instance_runs_alone: forall ctxs mtrs iid npcs s mflops,
    OutConnsOk (mtrs_output_vids mtrs) npcs ->
    hfind [HEltVid iid] s = Some mflops ->
    succeeds (trsVModuleInsMTrs decls funcs ctxs [] s mtrs iid npcs) = true ->
    succeeds (trsVModuleInsMTrs decls funcs ctxs []
                (HMapStr [(iid, mflops)]) mtrs iid npcs) = true.
  Proof.
    intros ctxs mtrs iid npcs s mflops Hout Hfind Hrun.
    unfold trsVModuleInsMTrs in *; cbn [app] in *.
    pose proof (inputs_total [] s (mtrs_input_vids mtrs) npcs HMapEmpty) as Hi1.
    pose proof (inputs_total [] (HMapStr [(iid, mflops)]) (mtrs_input_vids mtrs)
                  npcs HMapEmpty) as Hi2.
    destruct (trsVModuleInsMTrsInputs _ _ _ s _ _ _) as [in1|];
      [|discriminate].
    destruct (trsVModuleInsMTrsInputs _ _ _ (HMapStr _) _ _ _) as [in2|];
      [|discriminate].
    rewrite Hfind in Hrun; cbn in Hrun |- *.
    rewrite vid_eqb_refl; cbn.
    pose proof (outputs_indep ctxs [] (mtrs_output_vids mtrs) npcs s
                  (HMapStr [(iid, mflops)])
                  (snd (mtrs_func mtrs in1 mflops))
                  (snd (mtrs_func mtrs in2 mflops)) Hout) as Ho.
    destruct (trsVModuleInsMTrsOutputs _ _ _ _ s _ _ _); [|discriminate].
    destruct (trsVModuleInsMTrsOutputs _ _ _ _ (HMapStr _) _ _ _);
      [reflexivity|discriminate].
  Qed.

  Lemma vid_eqb_neq: forall a b, a <> b -> vid_eqb a b = false.
  Proof.
    intros a b Hne; destruct (vid_eqb a b) eqn:E; [|reflexivity].
    apply vid_eqb_eq in E; contradiction.
  Qed.

  (** [proc] is a top-level instance (position [[]]) of a known child whose
      output ports go to lvalues. If its trigger list names some [v] other
      than the instance itself, and it runs in at least one state [s], then
      it runs in a state lacking [v], which [ProcWfExecSucc] forbids. Nothing
      is assumed about the child's transition function. *)
  Theorem instance_not_source_wf:
    forall proc mid params iid npcs mtrs v s u,
      proc_pos proc = [] ->
      proc_evu proc = EvalUnitModuleIns
        (VModuleInsOne mid params (VHierInsOne iid (VPortConnsNamed npcs))) ->
      mtrss mid = Sret mtrs ->
      OutConnsOk (mtrs_output_vids mtrs) npcs ->
      In v (trig_stv (proc_trig proc)) -> v <> iid ->
      trsProc decls funcs mtrss proc s = Sret u ->
      ~ ProcSourceWf decls funcs mtrss proc.
  Proof.
    intros proc mid params iid npcs mtrs v s u Hpos Hevu Hm Hout Hv Hne Hrun [_ Hsucc].
    unfold trsProc, execEvalEvent in Hrun; rewrite Hpos, Hevu in Hrun.
    cbn in Hrun; rewrite Hm in Hrun.
    (* The instance's own sub-state must exist for it to run. *)
    destruct (hfind [HEltVid iid] s) as [mflops|] eqn:Hfind.
    2: { unfold trsVModuleInsMTrs in Hrun; cbn [app] in Hrun.
         destruct (trsVModuleInsMTrsInputs _ _ _ _ _ _ _); [|discriminate].
         rewrite Hfind in Hrun; discriminate. }
    set (s' := HMapStr [(iid, mflops)]).
    assert (Hok: succeeds (trsVModuleInsMTrs decls funcs HMapEmpty [] s' mtrs iid npcs) = true).
    { apply instance_runs_alone with (s := s); [exact Hout|exact Hfind|now rewrite Hrun]. }
    specialize (Hsucc s').
    unfold trsProc, execEvalEvent in Hsucc; rewrite Hpos, Hevu in Hsucc.
    cbn in Hsucc; rewrite Hm in Hsucc.
    destruct (trsVModuleInsMTrs _ _ _ _ s' _ _ _) as [u'|]; [|discriminate].
    destruct Hsucc as [_ Hpresent].
    rewrite Forall_forall in Hpresent.
    apply (Hpresent v Hv); cbn.
    rewrite vid_eqb_neq by exact Hne; reflexivity.
  Qed.

  (** Hence no module containing such an instance has a [ModuleWf]:
      [module_processes] demands [ProcSourceWf] of every process with a
      non-empty trigger list. *)
  Theorem instance_no_module_wf:
    forall mprocs VI VF proc mid params iid npcs mtrs v s u,
      In proc mprocs ->
      proc_pos proc = [] ->
      proc_evu proc = EvalUnitModuleIns
        (VModuleInsOne mid params (VHierInsOne iid (VPortConnsNamed npcs))) ->
      mtrss mid = Sret mtrs ->
      OutConnsOk (mtrs_output_vids mtrs) npcs ->
      In v (trig_stv (proc_trig proc)) -> v <> iid ->
      trsProc decls funcs mtrss proc s = Sret u ->
      ModuleWf decls funcs mtrss mprocs VI VF -> False.
  Proof.
    intros mprocs VI VF proc mid params iid npcs mtrs v s u
      Hin Hpos Hevu Hm Hout Hv Hne Hrun M.
    pose proof (module_processes M) as Hp; rewrite Forall_forall in Hp.
    destruct (Hp proc (or_intror Hin)) as [Hnil|Hwf].
    - rewrite Hnil in Hv; destruct Hv.
    - eapply instance_not_source_wf; eassumption.
  Qed.
End InstanceGeneral.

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
    refine (@instance_not_source_wf _ _ _ _ ds fs ms proc 12%nat
              VParamValueAssignsNil 13%nat _ child 0%nat no_input _
              _ _ _ _ _ _ runs_without_input).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - cbn; split; intros _; exact I.
    - rewrite instance_sensitive_to_input; left; reflexivity.
    - discriminate.
  Qed.

  (** Hence no [ModuleWf] exists, whatever [VI] and [VF] are. *)
  Theorem no_module_wf: forall VI VF, ModuleWf ds fs ms ps VI VF -> False.
  Proof.
    intros VI VF M.
    refine (@instance_no_module_wf _ _ _ _ ds fs ms ps VI VF proc 12%nat
              VParamValueAssignsNil 13%nat _ child 0%nat no_input _
              _ _ _ _ _ _ _ runs_without_input M).
    - rewrite instance_is_only_process; left; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - cbn; split; intros _; exact I.
    - rewrite instance_sensitive_to_input; left; reflexivity.
    - discriminate.
  Qed.
End InstanceOnly.
