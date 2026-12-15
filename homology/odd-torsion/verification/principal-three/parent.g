Read("nested.g");Read("coarse-3.g");;
PP:=ParentPresentation(coarse);;
out:=OutputTextFile("parent.json",false);SetPrintFormattingStatus(out,false);
PrintTo(out,"[",PP[2],",",List(RelatorsOfFpGroup(PP[1]),LetterRepAssocWord),"]\n");CloseStream(out);
Print("SIEGEL_PARENT_DONE\n");QUIT;
