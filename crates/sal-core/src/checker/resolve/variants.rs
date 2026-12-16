use super::{Item, Lookup, NameIndex, Resolver, Scope, Span, diag, own_name};

impl NameIndex {
    pub(super) fn index_declarations<'a>(items: impl IntoIterator<Item = &'a Item>) -> Self {
        let mut index = Self::default();
        for item in items.into_iter().filter(|item| !matches!(item, Item::Test(_) | Item::Law(_) | Item::Use(_))) {
            let namespace = item.namespace_path();
            let scope = Scope { namespace: namespace.to_vec(), visibility: item.visibility() };
            let head = item.name();
            let qualified = own_name(namespace, head);
            if !namespace.is_empty() {
                index.short.entry(head.to_string()).or_insert_with(|| qualified.clone());
            }
            if matches!(item, Item::Record(_)) {
                index.records.insert(qualified.clone());
            }
            if item.namespace() == "type" {
                index.types.insert(qualified, scope.clone());
            } else {
                index.values.insert(qualified, scope.clone());
            }
            if let Item::Choice(choice) = item {
                let owner = item.qualified_name();
                for variant in &choice.variants {
                    let vname = variant.name.as_str();
                    let vq = own_name(namespace, vname);
                    if !vname.contains("::") {
                        let full = format!("{owner}::{vname}");
                        index.owners.entry(vq.clone()).or_default().insert(owner.clone());
                        index.aliases.insert(full.clone(), vq.clone());
                        index.variants.insert(full, scope.clone());
                    }
                    if !namespace.is_empty() {
                        index.short.entry(vname.to_string()).or_insert_with(|| vq.clone());
                    }
                    index.variants.insert(vq, scope.clone());
                }
            }
        }
        index
    }


    pub(super) fn declaration(&self, owner: &str, short: String) -> String {
        if self.owners.get(&short).is_some_and(|set| set.len() > 1) {
            let leaf = short.rsplit("::").next().unwrap_or_default();
            format!("{owner}::{leaf}")
        } else {
            short
        }
    }
}

impl Resolver<'_> {
    pub(super) fn constructor(&mut self, name: &mut String, span: Span, lookup: Lookup) {
        if lookup == Lookup::Callee && self.index.records.contains(name) { return; }
        if let Some(short) = self.index.aliases.get(name) {
            if self.index.owners[short].len() == 1 { name.clone_from(short); }
        } else if lookup != Lookup::Pattern && let Some(owners) = self.index.owners.get(name)
            && owners.len() > 1
        {
            let leaf = name.rsplit("::").next().unwrap_or_default();
            let choices = owners.iter().map(|o| format!("`{o}::{leaf}`")).collect::<Vec<_>>();
            self.diags.push(diag(&self.symbol, span,
                format!("ambiguous variant `{name}`; qualify as {}", choices.join(" or ")), None));
        }
    }
}
