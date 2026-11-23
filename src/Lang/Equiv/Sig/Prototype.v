(** M1 prototype: a combinational path through an instance.

    [Feedback]: [child c(.i1(a), .o1(u), .i2(w), .o2(y)); assign w = u;]
    with a stateless child computing [o1 = i1] and [o2 = i2]. The signal
    graph [a -> u -> w -> y] is acyclic, but the process graph has the cycle
    [c -> assign -> c].

    [StaleRegister]: [child c(.i(a), .o(y))] with a child whose output is
    its register, [o = r] and [r <= i].

    Main results, all closed under the global context:
    - [Feedback.no_process_ranking], [Feedback.signal_ranking]: no process
      ranking exists, but a signal ranking does.
    - [Feedback.source_state]: the source semantics settles.
    - [Feedback.input_slot_diverges]: no input time slot of the standard
      model ever finishes. [Feedback.conclusion_false]: hence the conclusion
      of [executable_clock_equiv] fails.
    - [StaleRegister.every_run_stale]: every input-then-clock run of the
      standard model ends with [y = 0], while the source's next state has
      [y = 1]. [StaleRegister.conclusion_false]: the conclusion of
      [executable_clock_equiv] fails for every [flops1]. *)

Require Import Coq.Lists.List Coq.Arith.PeanoNat.
Import ListNotations.
Require Import Lib.Lib Lang.Syntax Lang.Semantics.
Require Import Lang.Equiv.Standard Lang.Equiv.TrsProc Lang.Equiv.UpdGraph
  Lang.Equiv.ProcUpdGraph Lang.Equiv.RankedGraph Lang.Equiv.StfStd
  Lang.Equiv.ModuleBridge Lang.Equiv.ClockEquivalence.

Set Implicit Arguments.

Module Common.
  #[export] Instance ids: vid_t_c := {| vid_t := nat |}.
  #[export] Instance idops: vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
  #[export] Existing Instance SZ_sz_ops.
  #[export] Existing Instance hmap_array_ops.

  Definition port (dir: VPortDirection) (id: nat): VAnsiPortDecl :=
    VAnsiPortDeclVar (Some (VVarPortHeaderO (Some dir)
      (VDataTypeIntVec VLogic VPackedDimsNil))) id.

  Definition opt (k: nat) (o: option hmap): list (nat * hmap) :=
    match o with Some v => [(k, v)] | None => [] end.

  Definition genStep (ev: Event) (p: Process) (o: option Event): option Event :=
    match genEvalEvent ev p with Some n => Some n | None => o end.

  Lemma gen_eq: forall ev ps r r', GenEvalEvents ev ps r r' ->
    length ps = length r /\ r' = map (fun po => genStep ev (fst po) (snd po)) (combine ps r).
  Proof.
    induction 1; [split; reflexivity|].
    destruct IHGenEvalEvents as [Hl ->]; subst noev; split; [simpl; congruence|reflexivity].
  Qed.

  Lemma gen_complete: forall ev ps r, length ps = length r ->
    GenEvalEvents ev ps r (map (fun po => genStep ev (fst po) (snd po)) (combine ps r)).
  Proof.
    induction ps as [|p ps IH]; intros [|o r] Hl; try discriminate; [constructor|].
    simpl; constructor; [reflexivity|apply IH; simpl in Hl; congruence].
  Qed.

  Lemma ipsAll_of_flops: forall mprocs (ins: InitState) fl L,
    initState (ipsFlops mprocs fl) = HMapStr L ->
    initState (ipsAll mprocs ins fl) = HMapStr (ins ++ L).
  Proof.
    intros mprocs ins fl L H; unfold initState, ipsFlops, ipsAll in *; cbn in *.
    injection H as <-; reflexivity.
  Qed.

  Lemma present_str: forall k (u: State), hfind [HEltVid k] u <> None -> HMapStrEmpty u.
  Proof. intros k [] H; simpl in *; tauto. Qed.

  (** A time slot preserves any invariant that every event step preserves,
      that survives moving the NBA region into the active region, and that
      gives [Q] once both regions are empty. *)
  Lemma events_preserve: forall ds fs ms procs (P: State -> Region -> Region -> Prop),
    (forall s a n s' a' n', ExecEvent ds fs ms procs s a n s' a' n' -> P s a n -> P s' a' n') ->
    forall s a n s' a' n', ExecEvents ds fs ms procs s a n s' a' n' -> P s a n -> P s' a' n'.
  Proof. intros ds fs ms procs P Hstep; induction 1; eauto. Qed.

  Lemma slot_invariant: forall ds fs ms procs (P: State -> Region -> Region -> Prop) (Q: State -> Prop),
    (forall s a n s' a' n', ExecEvent ds fs ms procs s a n s' a' n' -> P s a n -> P s' a' n') ->
    (forall s nbas, P s (nilR procs) nbas -> P s nbas (nilR procs)) ->
    (forall s, P s (nilR procs) (nilR procs) -> Q s) ->
    forall s act nba t, ExecTimeSlot ds fs ms procs s act nba t -> P s act nba -> Q t.
  Proof.
    intros ds fs ms procs P Q Hstep Hmove Hdone; induction 1; intros Hp.
    - exact (Hdone _ Hp).
    - apply IHExecTimeSlot. eapply events_preserve; eassumption.
    - apply IHExecTimeSlot, Hmove, Hp.
  Qed.

  Lemma region_split2: forall (x0 x1: option Event) r1 e r2,
    r1 ++ e :: r2 = [x0; x1] ->
    (r1 = [] /\ e = x0 /\ r2 = [x1]) \/ (r1 = [x0] /\ e = x1 /\ r2 = []).
  Proof.
    intros x0 x1 r1 e r2 Heq.
    destruct r1 as [|y0 [|y1 r1]]; inversion Heq; subst; auto.
    destruct r1; discriminate.
  Qed.

  Lemma set_bits1: forall (str: list (vid_t * hmap)) k b, haccessV str k <> None ->
    haccessV (hbinUStr1 hupds str [(k, HMapBits b)]) k = Some (HMapBits b).
  Proof.
    induction str as [|[k' v] str IH]; intros k b Hs; [exfalso; apply Hs; reflexivity|].
    cbn in *.
    lazymatch type of Hs with context [if ?c then _ else _] => destruct c eqn:Hk end.
    - apply vid_eqb_eq in Hk; subst. rewrite !vid_eqb_refl; cbn; destruct v; reflexivity.
    - apply IH, Hs.
  Qed.

  Lemma hfind_set_bits: forall (s: State) k b, hfind [HEltVid k] s <> None ->
    hfind [HEltVid k] (hupds s (HMapStr [(k, HMapBits b)])) = Some (HMapBits b).
  Proof.
    intros [|b0|a0|str] k b Hs; try (exfalso; apply Hs; reflexivity).
    cbn [hfind hmove haccessO hupds] in *.
    unfold hbinUStr; rewrite haccessV_app.
    destruct (haccessV str k) eqn:Hstr; [|exfalso; apply Hs; reflexivity].
    rewrite set_bits1 by (rewrite Hstr; discriminate); reflexivity.
  Qed.

  (** [hfind] on a two-step path only depends on the first step. *)
  Lemma hfind_path2: forall (s t: State) k e, hfind [HEltVid k] s = hfind [HEltVid k] t ->
    hfind [HEltVid k; e] s = hfind [HEltVid k; e] t.
  Proof.
    intros s t k e H; cbn [hfind] in *. revert H.
    lazymatch goal with |- _ -> match ?a with _ => _ end = match ?b with _ => _ end =>
      destruct a, b end; intros H; first [discriminate H|reflexivity|(injection H as ->; reflexivity)].
  Qed.
End Common.

Module Feedback.
  Import Common.

  Definition ports := VAnsiPortDeclsCons (port VPortDirectionInput 0%nat)
    (VAnsiPortDeclsCons (port VPortDirectionOutput 1%nat)
      (VAnsiPortDeclsCons (port VPortDirectionOutput 2%nat)
        (VAnsiPortDeclsOne (port VPortDirectionOutput 3%nat)))).

  (** [o1] needs only [i1], and [o2] needs only [i2]. Missing inputs give
      missing outputs. *)
  Definition child: MTrs :=
    {| mtrs_input_vids := [10%nat; 20%nat]; mtrs_output_vids := [11%nat; 21%nat];
       mtrs_func := fun ins _ => (HMapEmpty,
         HMapStr (opt 11 (haccessO ins 10) ++ opt 21 (haccessO ins 20))) |}.

  (** The same function, but with no outputs unless all inputs are present.
      This is how an [MTrsOf] child with a total [format] behaves. *)
  Definition strict_child: MTrs :=
    {| mtrs_input_vids := [10%nat; 20%nat]; mtrs_output_vids := [11%nat; 21%nat];
       mtrs_func := fun ins _ => match haccessO ins 10, haccessO ins 20 with
         | Some x, Some z => (HMapEmpty, HMapStr [(11%nat, x); (21%nat, z)])
         | _, _ => (HMapEmpty, HMapEmpty) end |}.

  Definition inst := VModuleInsOne 12%nat VParamValueAssignsNil
    (VHierInsOne 13%nat (VPortConnsNamed
      (VNamedPortConnsCons (VNamedPortConnE 10%nat (VExprId 0%nat))
      (VNamedPortConnsCons (VNamedPortConnE 11%nat (VExprId 2%nat))
      (VNamedPortConnsCons (VNamedPortConnE 20%nat (VExprId 3%nat))
        (VNamedPortConnsOne (VNamedPortConnE 21%nat (VExprId 1%nat)))))))).
  Definition circuit := VModuleDeclAnsi 4%nat VParamPortsNil ports
    (VModuleItemsCons
      (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemIns inst)))
      (VModuleItemsOne (VModuleItemNonPort (VNonPortModuleOrGenerateItem
        (VModuleOrGenerateItemCommon (VModuleCommonItemContAssign
          (VContAssignNet (VAssignsOne (VAssignO (VExprId 3%nat) (VExprId 2%nat)))))))))).
  Definition ds := declsVModuleDecl circuit.
  Definition fs: Funcs := fmapEmpty.
  Definition ms: MTrss := fun _ => Sret child.
  Definition strict_ms: MTrss := fun _ => Sret strict_child.

  Definition evI: Event := EventEval true [] (EvalUnitModuleIns inst).
  Definition evA: Event := EventEval true [] (EvalUnitAssign (VExprId 3%nat) (VExprId 2%nat)).
  Definition p1: Process := {| proc_trig := TrigStvClk [0%nat; 3%nat]; proc_pos := [];
    proc_evu := EvalUnitModuleIns inst |}.
  Definition p2: Process := {| proc_trig := TrigStv [2%nat]; proc_pos := [];
    proc_evu := EvalUnitAssign (VExprId 3%nat) (VExprId 2%nat) |}.
  Definition ps := getProcs ds ms circuit.

  Lemma circuit_flat: FlatModule circuit.
  Proof. split; [reflexivity|repeat constructor]. Qed.

  Example procs_shape: ps = [getProcInputClk; p1; p2].
  Proof. reflexivity. Qed.

  (** ** Ranking *)

  (** Process level: the instance writes [u, y] and reads [a, w]; the
      assignment writes [w] and reads [u]. *)
  Definition process_graph: ugraph :=
    [getUNode ds fs ms (Hold [(0%nat,HMapBits szF0)]) getProcInputClk;
     getUNode ds fs ms (Compute [2%nat;1%nat] false) p1;
     getUNode ds fs ms (Compute [3%nat] false) p2].

  Example process_graph_deps:
    map deps process_graph = [[]; [0%nat;3%nat]; [2%nat]].
  Proof. reflexivity. Qed.

  Lemma no_process_ranking: forall rank, ~ RankedGraph rank process_graph.
  Proof.
    intros rank Hr.
    destruct (Hr _ (or_intror (or_introl eq_refl)) 3%nat
      (or_intror (or_introl eq_refl))) as [p [Hp [Hkey Hlt]]].
    destruct Hp as [<-|[<-|[<-|[]]]]; cbn in Hkey; try (exfalso; intuition congruence).
    destruct (Hr _ (or_intror (or_intror (or_introl eq_refl))) 2%nat
      (or_introl eq_refl)) as [p' [Hp' [Hkey' Hlt']]].
    destruct Hp' as [<-|[<-|[<-|[]]]]; cbn in Hkey'; try (exfalso; intuition congruence).
    cbn in Hlt, Hlt'. Lia.lia.
  Qed.

  (** Signal level, with [D(o1) = {i1}] and [D(o2) = {i2}]: one node per
      signal. Only [keys] and [deps] matter for the ranking. *)
  Definition sig_node (k: nat) (ds: list nat): unode :=
    {| keys := [k]; deps := ds; updOnce := false; updDone := false;
       updf := fun _ => HMapEmpty |}.
  Definition signal_graph: ugraph :=
    [sig_node 0 []; sig_node 2 [0%nat]; sig_node 3 [2%nat]; sig_node 1 [3%nat]].
  Definition signal_rank (k: nat): nat :=
    match k with 0 => 0 | 2 => 1 | 3 => 2 | _ => 3 end%nat.

  Lemma signal_ranking: RankedGraph signal_rank signal_graph.
  Proof.
    intros un Hun dep Hdep.
    destruct Hun as [<-|[<-|[<-|[<-|[]]]]]; cbn in Hdep; [contradiction| | |];
      destruct Hdep as [<-|[]].
    - exists (sig_node 0 []); split; [left; reflexivity|split; [left; reflexivity|cbn; Lia.lia]].
    - exists (sig_node 2 [0%nat]); split; [right; left; reflexivity|split; [left; reflexivity|cbn; Lia.lia]].
    - exists (sig_node 3 [2%nat]); split; [right; right; left; reflexivity|split; [left; reflexivity|cbn; Lia.lia]].
  Qed.

  (** ** Source semantics *)

  Definition one := HMapBits szF1.
  Definition ins: InitState := [(0%nat, one)].
  Definition flops: list InitState := [[(13%nat, HMapStr [])]; []].
  Definition seed: State := HMapStr [(0%nat, one); (13%nat, HMapStr [])].
  Definition noupd: State := HMapStr [(13%nat, HMapEmpty)].
  Definition settled: State :=
    HMapStr [(0%nat, one); (13%nat, HMapStr []); (2%nat, one); (3%nat, one); (1%nat, one)].

  Example seed_shape: initState (ipsAll (moduleProcs ds ms circuit) ins flops) = seed.
  Proof. reflexivity. Qed.

  (** The partial child converges in two sweeps: [u, w] first, then [y]. *)
  Example source_converges:
    trsM_iff_rep ds fs HMapEmpty ms circuit (seed, HMapEmpty) 2 =
      Sret (settled, noupd) /\
    trsVModuleDecl ds fs HMapEmpty ms circuit settled =
      Sret (settled, noupd).
  Proof. split; reflexivity. Qed.

  Lemma source_state: ExecutableStateOf ds fs ms circuit ins flops settled.
  Proof.
    exists (noupd).
    apply (proj1 (flat_module_lfp ds fs ms circuit circuit_flat _ _ _)).
    apply (proj2 (flat_module_rep ds fs ms circuit circuit_flat _ _ _)).
    exists 2%nat; exact source_converges.
  Qed.

  (** The strict child is stuck at the seed: [u, w, y] stay undriven. *)
  Example strict_source_stuck: forall n,
    trsM_iff_rep ds fs HMapEmpty strict_ms circuit (seed, HMapEmpty) n =
      Sret (seed, noupd) \/ n = 0%nat.
  Proof.
    induction n as [|n IH]; [right; reflexivity|left].
    destruct IH as [IH| ->]; cbn [trsM_iff_rep]; [rewrite IH|]; reflexivity.
  Qed.

  (** ** Standard semantics *)

  (** Update events wake sensitive processes whether or not a value
      changed. In the cycle [c -> u -> assign -> w -> c] some event is
      always pending, so no input time slot finishes. *)

  Definition S0 (o: option Event): Prop :=
    o = None \/ exists u, o = Some (EventUpd u) /\ hfind [HEltVid 0%nat] u <> None.
  Definition S1 (o: option Event): Prop :=
    o = None \/ o = Some evI \/ exists u, o = Some (EventUpd u) /\ hfind [HEltVid 2%nat] u <> None.
  Definition S2 (o: option Event): Prop :=
    o = None \/ o = Some evA \/ exists u, o = Some (EventUpd u) /\ hfind [HEltVid 3%nat] u <> None.

  Definition Inv (s: State) (act nba: Region): Prop :=
    nba = [None; None; None] /\ exists x0 x1 x2, act = [x0; x1; x2] /\
      S0 x0 /\ S1 x1 /\ S2 x2 /\ [x0; x1; x2] <> [None; None; None] /\
      hfind [HEltVid 0%nat] s <> None.

  Lemma inst_out: forall s uacts unbas, hfind [HEltVid 0%nat] s <> None ->
    execEvalEvent ds fs ms s [] (EvalUnitModuleIns inst) = Sret (uacts, unbas) ->
    hfind [HEltVid 2%nat] uacts <> None.
  Proof.
    intros s uacts unbas H0 Hev. cbn in Hev.
    unfold trsVModuleInsMTrs, trsVModuleInsMTrsInputs, trsVModuleInsMTrsInput,
      trsVModuleInsMTrsOutputs, trsVModuleInsMTrsOutput, evalExpr, wfind, declfind,
      lvposfind, ctxfind in Hev; cbn in Hev.
    destruct (haccessO s 0%nat) as [a|] eqn:Ha;
      [|exfalso; apply H0; cbn [hfind hmove]; rewrite Ha; reflexivity].
    destruct (haccessO s 3%nat) as [w|]; destruct (haccessO s 13%nat) as [f|];
      cbn in Hev; try discriminate; inversion Hev; subst; cbn; discriminate.
  Qed.

  Lemma assign_out: forall s uacts unbas,
    execEvalEvent ds fs ms s [] (EvalUnitAssign (VExprId 3%nat) (VExprId 2%nat)) =
      Sret (uacts, unbas) ->
    hfind [HEltVid 3%nat] uacts <> None.
  Proof.
    intros s uacts unbas Hev. cbn in Hev.
    unfold evalExpr, wfind, declfind, lvposfind in Hev; cbn in Hev.
    destruct (haccessO s 2%nat) as [u|]; cbn in Hev; try discriminate.
    inversion Hev; subst; cbn; discriminate.
  Qed.

  Lemma gen_p0: forall ev o, genStep ev getProcInputClk o = o.
  Proof. intros [] o; reflexivity. Qed.

  Ltac split_finds :=
    repeat match goal with |- context [hfind ?p ?x] => destruct (hfind p x) eqn:? end.

  Lemma gen_p1: forall u o, hfind [HEltVid 0%nat] u <> None \/ hfind [HEltVid 3%nat] u <> None ->
    genStep (EventUpd u) p1 o = Some evI.
  Proof.
    intros u o Hk; unfold genStep, genEvalEvent; cbn [p1 p2 proc_trig trig_stv TrigStv TrigStvClk existsb orb]. revert Hk.
    split_finds; intros Hk; try reflexivity; intuition congruence.
  Qed.

  Lemma gen_p1_shape: forall u o, S1 o -> S1 (genStep (EventUpd u) p1 o).
  Proof.
    intros u o Ho; unfold genStep, genEvalEvent; cbn [p1 p2 proc_trig trig_stv TrigStv TrigStvClk existsb orb].
    split_finds; first [right; left; reflexivity|exact Ho].
  Qed.

  Lemma gen_p2: forall u o, hfind [HEltVid 2%nat] u <> None -> genStep (EventUpd u) p2 o = Some evA.
  Proof.
    intros u o Hk; unfold genStep, genEvalEvent; cbn [p1 p2 proc_trig trig_stv TrigStv TrigStvClk existsb orb]. revert Hk.
    split_finds; intros Hk; [reflexivity|congruence].
  Qed.

  Lemma gen_p2_shape: forall u o, S2 o -> S2 (genStep (EventUpd u) p2 o).
  Proof.
    intros u o Ho; unfold genStep, genEvalEvent; cbn [p1 p2 proc_trig trig_stv TrigStv TrigStvClk existsb orb].
    split_finds; first [right; left; reflexivity|exact Ho].
  Qed.

  Lemma upd_present: forall s u k,
    hfind [HEltVid 0%nat] s <> None -> hfind [HEltVid k] u <> None ->
    hfind [HEltVid 0%nat] (eventUpdate s (EventUpd u)) <> None.
  Proof. intros s u k Hs Hk; eapply hfind_hupds_Some; [exact Hs|eapply present_str; exact Hk]. Qed.

  Lemma region_split: forall (x0 x1 x2: option Event) r1 e r2,
    r1 ++ e :: r2 = [x0; x1; x2] ->
    (r1 = [] /\ e = x0 /\ r2 = [x1; x2]) \/
    (r1 = [x0] /\ e = x1 /\ r2 = [x2]) \/
    (r1 = [x0; x1] /\ e = x2 /\ r2 = []).
  Proof.
    intros x0 x1 x2 r1 e r2 Heq.
    destruct r1 as [|y0 [|y1 [|y2 r1]]]; inversion Heq; subst; auto.
    destruct r1; discriminate.
  Qed.

  Lemma step_inv: forall s act nba s' act' nba',
    ExecEvent ds fs ms ps s act nba s' act' nba' -> Inv s act nba -> Inv s' act' nba'.
  Proof.
    intros s act nba s' act' nba' Hstep [Hnba [x0 [x1 [x2 [Hact [H0 [H1 [H2 [Hne Hs]]]]]]]]].
    subst act nba. rewrite procs_shape in Hstep. inversion Hstep; subst.
    - (* An update or clock event. *)
      rename H3 into Hg1, H4 into Hg2, H5 into Hps, H8 into Hclk, H into Hreg.
      apply gen_eq in Hg1 as [Hl1 ->]; apply gen_eq in Hg2 as [Hl2 ->].
      destruct (@region_split _ _ _ _ _ _ Hreg) as [[-> [<- ->]]|[[-> [<- ->]]|[-> [<- ->]]]].
      + (* slot 0: the input update wakes the instance. *)
        destruct procs1; cbn in Hl1; try discriminate Hl1. inversion Hps; subst.
        destruct H0 as [H0|[u [Hu Hk]]]; [discriminate|inversion Hu; subst ev].
        cbn [map combine fst snd app].
        split; [reflexivity|]. do 3 eexists; split; [reflexivity|].
        rewrite gen_p1 by (left; exact Hk).
        split; [left; reflexivity|]. split; [right; left; reflexivity|].
        split; [apply gen_p2_shape; exact H2|]. split; [discriminate|].
        eapply upd_present; eassumption.
      + (* slot 1: the instance's outputs wake the assignment. *)
        destruct procs1 as [|q0 [|q1 procs1]]; cbn in Hl1; try discriminate Hl1;
          inversion Hps; subst.
        destruct H1 as [H1|[H1|[u [Hu Hk]]]]; try discriminate;
          [inversion H1; subst ev; contradiction|inversion Hu; subst ev].
        cbn [map combine fst snd app].
        split; [reflexivity|]. do 3 eexists; split; [reflexivity|].
        rewrite gen_p0, gen_p2 by exact Hk.
        split; [exact H0|]. split; [left; reflexivity|]. split; [right; left; reflexivity|].
        split; [discriminate|]. eapply upd_present; eassumption.
      + (* slot 2: the assignment's update wakes the instance. *)
        destruct procs1 as [|q0 [|q1 [|q2 procs1]]]; cbn in Hl1; try discriminate Hl1;
          inversion Hps; subst.
        destruct H2 as [H2|[H2|[u [Hu Hk]]]]; try discriminate;
          [inversion H2; subst ev; contradiction|inversion Hu; subst ev].
        cbn [map combine fst snd app].
        split; [reflexivity|]. do 3 eexists; split; [reflexivity|].
        rewrite gen_p0, gen_p1 by (right; exact Hk).
        split; [exact H0|]. split; [right; left; reflexivity|]. split; [left; reflexivity|].
        split; [discriminate|]. eapply upd_present; eassumption.
    - (* An active evaluation replaces its slot by its update. *)
      rename H into Hev, H3 into Hr.
      inversion Hr as [region region1 ev region2 Hreg nregion nev Hn]; subst.
      symmetry in Hreg.
      destruct (@region_split _ _ _ _ _ _ Hreg) as [[-> [Hx ->]]|[[-> [Hx ->]]|[-> [Hx ->]]]];
        subst.
      + destruct H0 as [H0|[? [H0 _]]]; discriminate.
      + destruct H1 as [H1|[H1|[? [H1 _]]]]; try discriminate; inversion H1; subst.
        split; [reflexivity|]. do 3 eexists; split; [reflexivity|].
        split; [exact H0|]. split; [right; right; eexists; split; [reflexivity|eapply inst_out; eassumption]|].
        split; [exact H2|]. split; [discriminate|exact Hs].
      + destruct H2 as [H2|[H2|[? [H2 _]]]]; try discriminate; inversion H2; subst.
        split; [reflexivity|]. do 3 eexists; split; [reflexivity|].
        split; [exact H0|]. split; [exact H1|].
        split; [right; right; eexists; split; [reflexivity|eapply assign_out; eassumption]|].
        split; [discriminate|exact Hs].
    - (* No NBA evaluation is ever scheduled. *)
      rename H3 into Hr.
      inversion Hr as [region region1 ev region2 Hreg nregion nev Hn]; subst.
      symmetry in Hreg.
      destruct (@region_split _ _ _ _ _ _ Hreg) as [[-> [Hx ->]]|[[-> [Hx ->]]|[-> [Hx ->]]]];
        subst.
      + destruct H0 as [H0|[? [H0 _]]]; discriminate.
      + destruct H1 as [H1|[H1|[? [H1 _]]]]; discriminate.
      + destruct H2 as [H2|[H2|[? [H2 _]]]]; discriminate.
  Qed.

  Lemma events_inv: forall s act nba s' act' nba',
    ExecEvents ds fs ms ps s act nba s' act' nba' -> Inv s act nba -> Inv s' act' nba'.
  Proof.
    induction 1; intros Hinv; [exact Hinv|].
    apply IHExecEvents; eapply step_inv; eassumption.
  Qed.

  Lemma nilR_ps: nilR ps = [None; None; None].
  Proof. reflexivity. Qed.

  Lemma no_slot: forall s act t, Inv s act (nilR ps) -> ~ ExecTimeSlot ds fs ms ps s act (nilR ps) t.
  Proof.
    intros s act t Hinv Hslot.
    pose proof Hinv as [_ [x0 [x1 [x2 [-> [_ [_ [_ [Hne _]]]]]]]]].
    inversion Hslot; subst.
    all: try (cbn in *; congruence).
    match goal with H: ExecActiveRegion _ _ _ _ _ _ _ _ |- _ =>
      destruct (events_inv H Hinv) as [_ [y0 [y1 [y2 [Heq [_ [_ [_ [Hne' _]]]]]]]]] end.
    rewrite nilR_ps in Heq; congruence.
  Qed.

  (** No input time slot finishes, from any state where [a] is present,
      for any new input that sets [a]. *)
  Theorem input_slot_diverges: forall st0 ins1 t,
    hfind [HEltVid 0%nat] st0 <> None -> hfind [HEltVid 0%nat] (HMapStr ins1) <> None ->
    ~ ExecTimeSlot ds fs ms ps st0 (inputsR ps ins1) (nilR ps) t.
  Proof.
    intros st0 ins1 t Hs Hi; apply no_slot.
    destruct ins1 as [|b ins1]; [exfalso; apply Hi; reflexivity|].
    split; [reflexivity|]. do 3 eexists; split; [reflexivity|].
    split; [right; eexists; split; [reflexivity|exact Hi]|].
    split; [left; reflexivity|]. split; [left; reflexivity|].
    split; [discriminate|exact Hs].
  Qed.

  (** Hence the conclusion of [executable_clock_equiv] fails at this
      configuration, whatever [flops1] is: the source state exists, but the
      standard side has no run. *)
  Theorem conclusion_false: ~ exists flops1,
    ExecutableTrsF ds fs ms circuit ins flops flops1 /\
    forall stf, ExecutableStateOf ds fs ms circuit ins flops1 stf <->
      exists mid,
        ExecTimeSlot ds fs ms (getProcs ds ms circuit)
          settled (inputsR (getProcs ds ms circuit) ins) (nilR (getProcs ds ms circuit)) mid /\
        ExecTimeSlot ds fs ms (getProcs ds ms circuit)
          mid (clkR (getProcs ds ms circuit)) (nilR (getProcs ds ms circuit)) stf.
  Proof.
    intros [flops1 [[s [computed [Hlfp Hnext]]] Hiff]].
    (* [flops1] has the same initial state as [flops], so [settled] is its
       source state. *)
    assert (Hseed: initState (ipsAll (moduleProcs ds ms circuit) ins flops1) = seed).
    {
      assert (Hfix: s = settled /\ computed = noupd).
      { pose proof (proj1 (executable_state_iff ds fs ms circuit circuit_flat ins flops s)
          (ex_intro _ computed Hlfp)) as Hst.
        pose proof (proj1 (executable_state_iff ds fs ms circuit circuit_flat ins flops settled)
          source_state) as Hst'.
        pose proof (StateOf_det Hst Hst') as ->; split; [reflexivity|].
        destruct Hlfp as [_ Hfix]; cbn in Hfix; inversion Hfix; reflexivity. }
      destruct Hfix as [-> ->].
      lazymatch type of Hnext with ?l = _ =>
        let l' := eval vm_compute in l in change l with l' in Hnext end.
      symmetry in Hnext; apply (ipsAll_of_flops ins) in Hnext.
      rewrite Hnext; reflexivity. }
    assert (Hsrc: ExecutableStateOf ds fs ms circuit ins flops1 settled).
    { destruct source_state as [c Hc]; exists c; rewrite Hseed; exact Hc. }
    destruct (proj1 (Hiff settled) Hsrc) as [mid [Hin _]].
    eapply input_slot_diverges; [| |exact Hin]; discriminate.
  Qed.
End Feedback.

Module StaleRegister.
  Import Common.

  Definition ports := VAnsiPortDeclsCons (port VPortDirectionInput 0%nat)
    (VAnsiPortDeclsOne (port VPortDirectionOutput 1%nat)).

  (** Register [r] (key 20) is the child's state; [o = r] and [r <= i]. *)
  Definition child: MTrs :=
    {| mtrs_input_vids := [10%nat]; mtrs_output_vids := [11%nat];
       mtrs_func := fun ins fl =>
         (HMapStr (opt 20 (haccessO ins 10)), HMapStr (opt 11 (haccessO fl 20))) |}.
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
  Definition ps := getProcs ds ms circuit.

  Definition pI: Process := {| proc_trig := TrigStvClk [0%nat]; proc_pos := [];
    proc_evu := EvalUnitModuleIns inst |}.
  Example procs_shape: ps = [getProcInputClk; pI].
  Proof. reflexivity. Qed.

  Lemma circuit_flat: FlatModule circuit.
  Proof. split; [reflexivity|repeat constructor]. Qed.

  Definition zero := HMapBits szF0.
  Definition one := HMapBits szF1.
  Definition ins: InitState := [(0%nat, one)].
  Definition flops0: list InitState := [[(13%nat, HMapStr [(20%nat, zero)])]].
  Definition st0: State := HMapStr [(0%nat, one); (13%nat, HMapStr [(20%nat, zero)]); (1%nat, zero)].

  Definition upd: State := HMapStr [(13%nat, HMapStr [(20%nat, one)])].
  Lemma start_state: ExecutableStateOf ds fs ms circuit ins flops0 st0.
  Proof.
    exists upd.
    apply (proj1 (flat_module_lfp ds fs ms circuit circuit_flat _ _ _)).
    apply (proj2 (flat_module_rep ds fs ms circuit circuit_flat _ _ _)).
    exists 1%nat; split; reflexivity.
  Qed.

  (** The input slot re-evaluates the instance; nothing changes. *)
  Definition outs: State := HMapStr [(1%nat, zero)].
  Definition mid := hupds (hupds st0 (HMapStr ins)) outs.
  (** At the clock, the instance's active outputs are discarded and only
      its state update is scheduled. *)
  Definition final := hupds mid upd.

  Example final_stale:
    hfind [HEltVid 1%nat] final = Some zero /\
    hfind [HEltVid 13%nat; HEltVid 20%nat] final = Some one.
  Proof. split; reflexivity. Qed.

  Lemma input_slot: ExecTimeSlot ds fs ms ps st0 (inputsR ps ins) (nilR ps) mid.
  Proof.
    eapply ExecTimeSlotActive; [discriminate| |constructor].
    eapply ExecEventsStep.
    { eapply ExecEventUpdClk with (procs1 := []) (proc := getProcInputClk) (procs2 := [pI]) (act11 := [])
        (act12 := [None]); [apply gen_complete; reflexivity|apply gen_complete; reflexivity|reflexivity|reflexivity|discriminate]. }
    eapply ExecEventsStep.
    { eapply ExecEventEvalActive with (cpos := proc_pos pI) (evu := proc_evu pI) (uacts := outs); [reflexivity|].
      eapply ExecEventRegionStep with (region1 := [None]) (region2 := []); reflexivity. }
    eapply ExecEventsStep.
    { eapply ExecEventUpdClk with (procs1 := [getProcInputClk]) (proc := pI) (procs2 := []) (act11 := [None]) (act12 := []);
        [apply gen_complete; reflexivity|apply gen_complete; reflexivity|reflexivity|reflexivity|discriminate]. }
    constructor.
  Qed.

  Lemma clock_slot: ExecTimeSlot ds fs ms ps mid (clkR ps) (nilR ps) final.
  Proof.
    eapply ExecTimeSlotActive; [discriminate| |].
    - eapply ExecEventsStep.
      { eapply ExecEventUpdClk with (procs1 := []) (proc := getProcInputClk) (procs2 := [pI]) (act11 := [])
          (act12 := [None]); [apply gen_complete; reflexivity|apply gen_complete; reflexivity|reflexivity|reflexivity|exact I]. }
      eapply ExecEventsStep; [|constructor].
      eapply ExecEventEvalNBA with (cpos := proc_pos pI) (evu := proc_evu pI) (unbas := upd) (curNba := None); [reflexivity| | |].
      + eapply ExecEventRegionStep with (region1 := [None]) (region2 := []); reflexivity.
      + eapply ExecEventRegionStep with (region1 := [None]) (region2 := []); reflexivity.
      + exists [None], [], [None], [], None; repeat split; reflexivity.
    - eapply ExecTimeSlotNBA; [discriminate|].
      eapply ExecTimeSlotActive; [discriminate| |constructor].
      eapply ExecEventsStep.
      { eapply ExecEventUpdClk with (procs1 := [getProcInputClk]) (proc := pI) (procs2 := [])
          (act11 := [None]) (act12 := []);
          [apply gen_complete; reflexivity|apply gen_complete; reflexivity|reflexivity|reflexivity|discriminate]. }
      constructor.
  Qed.

  Definition ynew: State := HMapStr [(1%nat, one)].
  (** [final] is not a source fixed point: the instance would set [y] to the
      new register value. *)
  Example final_not_fixed:
    trsProcs ds fs ms ps (final, HMapEmpty) =
      Sret (hupds final ynew, upd).
  Proof. reflexivity. Qed.

  Lemma final_not_source: forall ins1 flops1,
    ~ ExecutableStateOf ds fs ms circuit ins1 flops1 final.
  Proof.
    intros ins1 flops1 Hs.
    apply (executable_state_iff ds fs ms circuit circuit_flat) in Hs as [computed Hrun].
    pose proof (source_terminal Hrun) as Hterm.
    vm_compute in Hterm; inversion Hterm.
  Qed.

  (** The conclusion of [executable_clock_equiv] fails here for every
      [flops1]: the standard run ends with a stale output, and no source
      state has that shape. *)
  Theorem conclusion_false: ~ exists flops1,
    forall stf, ExecutableStateOf ds fs ms circuit ins flops1 stf <->
      exists mid,
        ExecTimeSlot ds fs ms ps st0 (inputsR ps ins) (nilR ps) mid /\
        ExecTimeSlot ds fs ms ps mid (clkR ps) (nilR ps) stf.
  Proof.
    intros [flops1 Hiff].
    apply (@final_not_source ins flops1), Hiff.
    exists mid; split; [exact input_slot|exact clock_slot].
  Qed.

  (** ** Every run ends stale *)

  Definition evT: Event := EventEval true (proc_pos pI) (proc_evu pI).
  Definition evN: Event := EventEval false (proc_pos pI) (proc_evu pI).
  Definition yzero: State := HMapStr [(1%nat, zero)].
  Definition R0: State := HMapStr [(20%nat, zero)].

  Ltac split_finds :=
    repeat match goal with |- context [hfind ?p ?x] => destruct (hfind p x) eqn:? end.

  (** With the register at 0, the instance's active output is [y := 0]. *)
  Lemma inst_active: forall s uacts unbas,
    hfind [HEltVid 13%nat] s = Some R0 ->
    execEvalEvent ds fs ms s (proc_pos pI) (proc_evu pI) = Sret (uacts, unbas) -> uacts = yzero.
  Proof.
    intros s uacts unbas Hr Hev. cbn in Hev.
    unfold trsVModuleInsMTrs, trsVModuleInsMTrsInputs, trsVModuleInsMTrsInput,
      trsVModuleInsMTrsOutputs, trsVModuleInsMTrsOutput, evalExpr, wfind, declfind,
      lvposfind, ctxfind in Hev; cbn in Hev.
    cbn [hfind hmove] in Hr. revert Hev Hr.
    repeat match goal with |- context [haccessO ?h ?k] => destruct (haccessO h k) eqn:? end;
      intros Hev Hr; try discriminate Hr; inversion Hr; subst;
      cbn in Hev; inversion Hev; reflexivity.
  Qed.

  (** The instance's NBA output only touches its own state key. *)
  Definition NoKey (u: State): Prop :=
    HMapStrEmpty u /\ hfind [HEltVid 0%nat] u = None /\ hfind [HEltVid 1%nat] u = None.

  Lemma inst_nba: forall s uacts unbas,
    execEvalEvent ds fs ms s (proc_pos pI) (proc_evu pI) = Sret (uacts, unbas) -> NoKey unbas.
  Proof.
    intros s uacts unbas Hev. cbn in Hev.
    unfold trsVModuleInsMTrs, trsVModuleInsMTrsInputs, trsVModuleInsMTrsInput,
      trsVModuleInsMTrsOutputs, trsVModuleInsMTrsOutput, evalExpr, wfind, declfind,
      lvposfind, ctxfind in Hev; cbn in Hev.
    revert Hev.
    repeat match goal with |- context [haccessO ?h ?k] => destruct (haccessO h k) eqn:? end.
    all: intros Hev; cbn in Hev; revert Hev.
    all: repeat match goal with |- context [haccessO ?h ?k] => destruct (haccessO h k) eqn:? end.
    all: intros Hev; cbn in Hev; try discriminate Hev.
    all: inversion Hev; subst; unfold NoKey; split; [exact I|split; reflexivity].
  Qed.

  Lemma gen_p0: forall ev o, genStep ev getProcInputClk o = o.
  Proof. intros [] o; reflexivity. Qed.

  Lemma gen_clk: forall o, genStep EventClkPosedge pI o = Some evN.
  Proof. reflexivity. Qed.

  Lemma gen_quiet: forall u o, hfind [HEltVid 0%nat] u = None -> genStep (EventUpd u) pI o = o.
  Proof.
    intros u o Hu; unfold genStep, genEvalEvent; cbn [pI proc_trig trig_stv TrigStvClk existsb orb].
    revert Hu; split_finds; intros Hu; [discriminate Hu|reflexivity].
  Qed.

  (*** The input slot keeps [y = 0] and the register at 0. *)

  Definition B0 (o: option Event): Prop := o = None \/ o = Some (EventUpd (HMapStr ins)).
  Definition B1 (o: option Event): Prop := o = None \/ o = Some evT \/ o = Some (EventUpd yzero).

  Definition IInv (s: State) (act nba: Region): Prop :=
    nba = [None; None] /\ hfind [HEltVid 1%nat] s = Some zero /\
    hfind [HEltVid 13%nat] s = Some R0 /\
    exists x0 x1, act = [x0; x1] /\ B0 x0 /\ B1 x1.

  Lemma input_step: forall s a n s' a' n',
    ExecEvent ds fs ms ps s a n s' a' n' -> IInv s a n -> IInv s' a' n'.
  Proof.
    intros s act nba s' act' nba' Hstep [Hn [Hy [Hr [x0 [x1 [Ha [H0 H1]]]]]]].
    subst act nba. rewrite procs_shape in Hstep. inversion Hstep; subst.
    - match goal with H: GenEvalEvents _ procs1 _ _ |- _ => apply gen_eq in H as [Hl1 ->] end.
      match goal with H: GenEvalEvents _ procs2 _ _ |- _ => apply gen_eq in H as [Hl2 ->] end.
      match goal with H: _ = procs1 ++ _ :: procs2 |- _ => rename H into Hps end.
      match goal with H: _ ++ Some _ :: _ = [_; _] |- _ => rename H into Hreg end.
      destruct (@region_split2 _ _ _ _ _ Hreg) as [[-> [<- ->]]|[-> [<- ->]]].
      + (* the input update wakes the instance *)
        destruct procs1; cbn in Hl1; try discriminate Hl1. inversion Hps; subst.
        destruct H0 as [H0|H0]; inversion H0; subst ev. cbn [map combine fst snd app eventUpdate].
        split; [reflexivity|].
        split; [rewrite hfind_hupds_absent by reflexivity; exact Hy|].
        split; [rewrite hfind_hupds_absent by reflexivity; exact Hr|].
        do 2 eexists; split; [reflexivity|]. split; [left; reflexivity|].
        right; left; reflexivity.
      + (* the instance's output [y := 0] wakes nobody *)
        destruct procs1 as [|q0 [|q1 procs1]]; cbn in Hl1; try discriminate Hl1.
        inversion Hps; subst.
        destruct H1 as [H1|[H1|H1]]; inversion H1; subst ev; [contradiction|].
        cbn [map combine fst snd app eventUpdate]. rewrite gen_p0.
        split; [reflexivity|].
        split; [apply hfind_set_bits; congruence|].
        split; [rewrite hfind_hupds_absent by reflexivity; exact Hr|].
        do 2 eexists; split; [reflexivity|]. split; [exact H0|left; reflexivity].
    - match goal with H: execEvalEvent _ _ _ _ _ _ = _ |- _ => rename H into Hev end.
      match goal with H: ExecEventRegion _ _ _ _ |- _ => rename H into Hreg0 end.
      inversion Hreg0 as [region region1 ev region2 Hreg nregion nev Hnr]; subst.
      symmetry in Hreg.
      destruct (@region_split2 _ _ _ _ _ Hreg) as [[-> [Hx ->]]|[-> [Hx ->]]]; subst.
      + destruct H0 as [H0|H0]; discriminate.
      + destruct H1 as [H1|[H1|H1]]; try discriminate. inversion H1; subst.
        pose proof (@inst_active _ _ _ Hr Hev) as ->.
        split; [reflexivity|]. split; [exact Hy|]. split; [exact Hr|].
        do 2 eexists; split; [reflexivity|]. split; [exact H0|right; right; reflexivity].
    - match goal with H: ExecEventRegion (Some _) _ _ _ |- _ => rename H into Hreg0 end.
      inversion Hreg0 as [region region1 ev region2 Hreg nregion nev Hnr]; subst.
      symmetry in Hreg.
      destruct (@region_split2 _ _ _ _ _ Hreg) as [[-> [Hx ->]]|[-> [Hx ->]]]; subst.
      + destruct H0 as [H0|H0]; discriminate.
      + destruct H1 as [H1|[H1|H1]]; discriminate.
  Qed.

  Lemma input_slot_result: forall mid',
    ExecTimeSlot ds fs ms ps st0 (inputsR ps ins) (nilR ps) mid' ->
    hfind [HEltVid 1%nat] mid' = Some zero /\ hfind [HEltVid 13%nat] mid' = Some R0.
  Proof.
    intros mid' Hslot.
    refine (@slot_invariant ds fs ms ps IInv
      (fun m => hfind [HEltVid 1%nat] m = Some zero /\ hfind [HEltVid 13%nat] m = Some R0)
      _ _ _ _ _ _ _ Hslot _).
    - exact input_step.
    - intros s nbas [Hn [Hy [Hr _]]]; subst nbas.
      split; [reflexivity|]. split; [exact Hy|]. split; [exact Hr|].
      exists None, None; split; [reflexivity|]. split; left; reflexivity.
    - intros s [_ [Hy [Hr _]]]; split; assumption.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists (Some (EventUpd (HMapStr ins))), None; split; [reflexivity|].
      split; [right; reflexivity|left; reflexivity].
  Qed.

  (*** The clock slot never writes [y]. *)

  Definition A0 (o: option Event): Prop := o = None \/ o = Some EventClkPosedge.
  Definition A1 (o: option Event): Prop :=
    o = None \/ o = Some evN \/ exists u, o = Some (EventUpd u) /\ NoKey u.
  Definition N1 (o: option Event): Prop := o = None \/ exists u, o = Some (EventUpd u) /\ NoKey u.

  Definition CInv (s: State) (act nba: Region): Prop :=
    hfind [HEltVid 1%nat] s = Some zero /\
    exists x0 x1 n1, act = [x0; x1] /\ nba = [None; n1] /\ A0 x0 /\ A1 x1 /\ N1 n1.

  Lemma clock_step: forall s a n s' a' n',
    ExecEvent ds fs ms ps s a n s' a' n' -> CInv s a n -> CInv s' a' n'.
  Proof.
    intros s act nba s' act' nba' Hstep [Hy [x0 [x1 [n1 [Ha [Hn [H0 [H1 Hn1]]]]]]]].
    subst act nba. rewrite procs_shape in Hstep. inversion Hstep; subst.
    - match goal with H: GenEvalEvents _ procs1 _ _ |- _ => apply gen_eq in H as [Hl1 ->] end.
      match goal with H: GenEvalEvents _ procs2 _ _ |- _ => apply gen_eq in H as [Hl2 ->] end.
      match goal with H: _ = procs1 ++ _ :: procs2 |- _ => rename H into Hps end.
      match goal with H: _ ++ Some _ :: _ = [_; _] |- _ => rename H into Hreg end.
      destruct (@region_split2 _ _ _ _ _ Hreg) as [[-> [<- ->]]|[-> [<- ->]]].
      + (* the posedge schedules the instance's NBA evaluation *)
        destruct procs1; cbn in Hl1; try discriminate Hl1. inversion Hps; subst.
        destruct H0 as [H0|H0]; inversion H0; subst ev. cbn [map combine fst snd app eventUpdate].
        rewrite gen_clk. split; [exact Hy|].
        do 3 eexists; split; [reflexivity|]. split; [reflexivity|].
        split; [left; reflexivity|]. split; [right; left; reflexivity|exact Hn1].
      + (* the instance's state update leaves [y] alone and wakes nobody *)
        destruct procs1 as [|q0 [|q1 procs1]]; cbn in Hl1; try discriminate Hl1.
        inversion Hps; subst.
        destruct H1 as [H1|[H1|[u [Hu [Hs [Hk0 Hk1]]]]]]; try discriminate;
          [inversion H1; subst ev; contradiction|inversion Hu; subst ev].
        cbn [map combine fst snd app eventUpdate]. rewrite gen_p0.
        split; [rewrite hfind_hupds_absent by assumption; exact Hy|].
        do 3 eexists; split; [reflexivity|]. split; [reflexivity|].
        split; [exact H0|]. split; [left; reflexivity|exact Hn1].
    - (* no active evaluation is ever scheduled *)
      match goal with H: ExecEventRegion (Some _) _ _ _ |- _ => rename H into Hreg0 end.
      inversion Hreg0 as [region region1 ev region2 Hreg nregion nev Hnr]; subst.
      symmetry in Hreg.
      destruct (@region_split2 _ _ _ _ _ Hreg) as [[-> [Hx ->]]|[-> [Hx ->]]]; subst.
      + destruct H0 as [H0|H0]; discriminate.
      + destruct H1 as [H1|[H1|[? [H1 _]]]]; discriminate.
    - (* the NBA evaluation puts the state update in the instance's slot *)
      match goal with H: execEvalEvent _ _ _ _ _ _ = _ |- _ => rename H into Hev end.
      match goal with H: NbaSameSlot _ _ _ _ _ _ |- _ => rename H into Hsame end.
      destruct Hsame as [act1 [act2 [nba1 [nba2 [old [Hlen [Hact [Hact' [Hnba Hnba']]]]]]]]].
      symmetry in Hact. subst act' nba'.
      destruct (@region_split2 _ _ _ _ _ Hact) as [[-> [Hx ->]]|[-> [Hx ->]]]; subst.
      + destruct H0 as [H0|H0]; discriminate.
      + destruct H1 as [H1|[H1|[? [H1 _]]]]; try discriminate. inversion H1; subst.
        symmetry in Hnba.
        destruct (@region_split2 _ _ _ _ _ Hnba) as [[-> [Hx ->]]|[-> [Hx ->]]];
          cbn in Hlen; try discriminate Hlen; subst.
        split; [exact Hy|].
        do 3 eexists; split; [reflexivity|]. split; [reflexivity|].
        split; [exact H0|]. split; [left; reflexivity|].
        right; eexists; split; [reflexivity|exact (@inst_nba _ _ _ Hev)].
  Qed.

  Lemma clock_slot_result: forall s t, hfind [HEltVid 1%nat] s = Some zero ->
    ExecTimeSlot ds fs ms ps s (clkR ps) (nilR ps) t -> hfind [HEltVid 1%nat] t = Some zero.
  Proof.
    intros s t Hy Hslot.
    refine (@slot_invariant ds fs ms ps CInv (fun m => hfind [HEltVid 1%nat] m = Some zero)
      _ _ _ _ _ _ _ Hslot _).
    - exact clock_step.
    - intros s' nbas [Hy' [x0 [x1 [n1 [Ha [Hn [_ [_ Hn1]]]]]]]]; subst nbas.
      split; [exact Hy'|]. exists None, n1, None.
      split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|].
      split; [|left; reflexivity].
      destruct Hn1 as [->|[u [-> Hu]]]; [left; reflexivity|right; right; eexists; split; [reflexivity|exact Hu]].
    - intros s' [Hy' _]; exact Hy'.
    - split; [exact Hy|]. exists (Some EventClkPosedge), None, None.
      split; [reflexivity|]. split; [reflexivity|].
      split; [right; reflexivity|]. split; left; reflexivity.
  Qed.

  (** The source's next state: registers [r = 1], hence [y = 1]. *)
  Definition flops1: list InitState := [[(13%nat, HMapStr [(20%nat, one)])]].
  Definition src1: State :=
    HMapStr [(0%nat, one); (13%nat, HMapStr [(20%nat, one)]); (1%nat, one)].

  Lemma next_flops: ExecutableTrsF ds fs ms circuit ins flops0 flops1.
  Proof.
    exists st0, upd; split; [|reflexivity].
    apply (proj1 (flat_module_lfp ds fs ms circuit circuit_flat _ _ _)).
    apply (proj2 (flat_module_rep ds fs ms circuit circuit_flat _ _ _)).
    exists 1%nat; split; reflexivity.
  Qed.

  Lemma src1_state: ExecutableStateOf ds fs ms circuit ins flops1 src1.
  Proof.
    exists upd.
    apply (proj1 (flat_module_lfp ds fs ms circuit circuit_flat _ _ _)).
    apply (proj2 (flat_module_rep ds fs ms circuit circuit_flat _ _ _)).
    exists 1%nat; split; reflexivity.
  Qed.

  (** Every run of the input slot followed by the clock slot ends with
      [y = 0]. The source's next state, like Verilator, has [y = 1]. *)
  Theorem every_run_stale: forall mid' t,
    ExecTimeSlot ds fs ms ps st0 (inputsR ps ins) (nilR ps) mid' ->
    ExecTimeSlot ds fs ms ps mid' (clkR ps) (nilR ps) t ->
    hfind [HEltVid 1%nat] t = Some zero /\
    forall src, ExecutableStateOf ds fs ms circuit ins flops1 src ->
      hfind [HEltVid 1%nat] src = Some one.
  Proof.
    intros mid' t Hin Hclk.
    split.
    - destruct (input_slot_result Hin) as [Hy _].
      exact (clock_slot_result Hy Hclk).
    - intros src Hsrc.
      apply (executable_state_iff ds fs ms circuit circuit_flat) in Hsrc.
      pose proof (proj1 (executable_state_iff ds fs ms circuit circuit_flat _ _ _) src1_state) as H1.
      pose proof (StateOf_det Hsrc H1) as ->; reflexivity.
  Qed.
End StaleRegister.
